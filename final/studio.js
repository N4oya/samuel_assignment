
'use strict';
// ---------------------------------------------------------------- state
// The tray is seen from above. Every cell holds a small stack of grains:
// h = how many grains are piled there, stack = their colors from bottom to top,
// glue = how many of the bottom grains are glued in place.
const H = 64;                                   // the most grains one cell can hold
let NX = 400, NY = 400;                         // cells across and down; changed when another tray is chosen
let h, glue, stack, active, arrived, spread, flying, texData, glueData, heightData;
function makeTray(nx, ny) {
  NX = nx; NY = ny;
  h = new Uint8Array(NX * NY); glue = new Uint8Array(NX * NY); stack = new Uint8Array(NX * NY * H);
  active = new Uint8Array(NX * NY);
  arrived = new Int32Array(NX * NY);            // the step in which a cell last received a grain
  spread = new Int8Array(NX * NY); flying = new Int32Array(NX * NY);
  texData = new Uint8Array(NX * NY * 4); glueData = new Uint8Array(NX * NY); heightData = new Uint8Array(NX * NY);
}
makeTray(NX, NY);

let palette = ['#f2ede4', '#e8b923', '#e2711d', '#c1272d', '#e58fa5', '#2e8b57', '#2aa6a1', '#1f4e9c', '#b98b4a', '#1c1b1a'];
const lut = new Uint8Array(256 * 3);            // grain byte -> rgb. byte = color index * 8 + shade
const rgbOf = hex => [parseInt(hex.slice(1, 3), 16), parseInt(hex.slice(3, 5), 16), parseInt(hex.slice(5, 7), 16)];
function buildLut() {
  palette.forEach((hex, i) => {
    const [r, g, b] = rgbOf(hex);
    for (let s = 0; s < 8; s++) {
      const k = 0.84 + s * 0.045, o = (i * 8 + s) * 3;
      lut[o] = Math.min(255, r * k); lut[o + 1] = Math.min(255, g * k); lut[o + 2] = Math.min(255, b * k);
    }
  });
}
buildLut();

const S = { tool: 'pour', color: 1, radius: 7, flow: 40, tiltX: 0, tiltY: 0, targetX: 0, targetY: 0,
            carve: 70, showGlue: false, light: 225, relief: 1.2,
            shape: 'square', size: 'medium', bg: '#1f1f1f' };
const PRESET_TILT = 2.4;   // the gentle range of the tilt handle (12 degrees); past it the sand is thrown
let dirty = true;

// ---------------------------------------------------------------- simulation
const DX = [1, 1, 0, -1, -1, -1, 0, 1], DY = [0, 1, 1, 1, 0, -1, -1, -1];
const DIST = [1, 1.4142, 1, 1.4142, 1, 1.4142, 1, 1.4142];
const TILT_HOLD = 1.65;   // strongest pull the tilt can have on the sand
const REPOSE = 1.0;       // steepest slope a loose pile can hold
let scan = 0, stepId = 0;

function wake(x, y) {
  const x0 = x > 0 ? x - 1 : 0, x1 = x < NX - 1 ? x + 1 : NX - 1, y0 = y > 0 ? y - 1 : 0, y1 = y < NY - 1 ? y + 1 : NY - 1;
  for (let yy = y0; yy <= y1; yy++) for (let xx = x0; xx <= x1; xx++) active[yy * NX + xx] = 1;
}

// Random numbers. The browser's own are too slow to ask for millions of times a frame, so the sand uses
// a small generator of its own (xorshift); rnd() gives a number from 0 up to 1.
let seed = ((Math.random() * 0xffffffff) | 0) || 1;
function rnd() { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return (seed >>> 8) * (1 / 16777216); }

const OFF = new Int32Array(8), BIAS = new Float32Array(8), INV = new Float32Array(8);
let stirred = false;      // the tray's tilt changed this frame: every cell is looked at, so nothing needs waking

// One step: every loose grain on top of a cell may move one cell.
// eager >= 1 makes grains more ready to move. It is raised when the tray is so full of moving sand that only
// a few steps fit in a frame, so that the sand keeps roughly the speed it would have had (see tick()).
function step(eager) {
  // A steeper tray does not make the sand stand taller against the wall: past TILT_HOLD the
  // pull stays the same and the sand only runs faster.
  let tx = S.tiltX, ty = S.tiltY;
  const m = Math.hypot(tx, ty);
  if (m > TILT_HOLD) { tx *= TILT_HOLD / m; ty *= TILT_HOLD / m; }
  scan = (scan + 1) & 3; stepId++;
  const xr = scan & 1, yr = scan & 2, W = NX, T = NY, sid = stepId, stir = stirred;
  const hh = h, gg = glue, st = stack, act = active, arr = arrived, sp = spread;
  for (let k = 0; k < 8; k++) { OFF[k] = DY[k] * W + DX[k]; BIAS[k] = tx * DX[k] + ty * DY[k]; INV[k] = 1 / DIST[k]; }
  // how much the tilt helps a grain toward each of the eight neighbours (diagonal ones are 1.41 cells away)
  const DIAG = 0.70711, b0 = tx, b1 = (tx + ty) * DIAG, b2 = ty, b3 = (ty - tx) * DIAG, b4 = -tx, b5 = -(tx + ty) * DIAG, b6 = -ty, b7 = (tx - ty) * DIAG;
  let r = seed, moved = 0;
  for (let yy = 0; yy < T; yy++) {
    const y = yr ? T - 1 - yy : yy, rim = y === 0 || y === T - 1;
    for (let xx = 0; xx < W; xx++) {
      const x = xr ? W - 1 - xx : xx, i = y * W + x;
      if (!act[i]) continue;
      if (arr[i] === sid) continue;          // a grain that just landed here waits for the next step, so nothing crosses the tray in one go
      const hi = hh[i];
      if (hi <= gg[i]) { if (!stir) act[i] = 0; continue; }
      r ^= r << 13; r ^= r >>> 17; r ^= r << 5;
      let best = REPOSE + ((r >>> 8) & 0xffff) * (0.5 / 65536), bk = -1;
      r ^= r << 13; r ^= r >>> 17; r ^= r << 5;
      const k0 = r & 7;
      if (rim || x === 0 || x === W - 1) {   // at the rim of the tray some neighbours do not exist
        for (let q = 0; q < 8; q++) {
          const k = (k0 + q) & 7, nx = x + DX[k], ny = y + DY[k];
          if (nx < 0 || ny < 0 || nx >= W || ny >= T) continue;
          const hn = hh[i + OFF[k]];
          if (hn >= H) continue;
          const sl = (hi - hn + BIAS[k]) * INV[k];
          if (sl > best) { best = sl; bk = k; }
        }
      } else {
        // Everywhere else the eight neighbours are written out one by one: this is the innermost work of the
        // whole tool, and spelled out like this it runs several times faster than a loop over a list.
        // The few random bits added to each slope only decide which way a grain goes when two ways are equally steep.
        let hn, sl;
        hn = hh[i + 1];     if (hn < H) { sl = hi - hn + b0 + (r & 7) * 2e-4;                    if (sl > best) { best = sl; bk = 0; } }
        hn = hh[i + W + 1]; if (hn < H) { sl = (hi - hn) * DIAG + b1 + ((r >>> 3) & 7) * 2e-4;  if (sl > best) { best = sl; bk = 1; } }
        hn = hh[i + W];     if (hn < H) { sl = hi - hn + b2 + ((r >>> 6) & 7) * 2e-4;           if (sl > best) { best = sl; bk = 2; } }
        hn = hh[i + W - 1]; if (hn < H) { sl = (hi - hn) * DIAG + b3 + ((r >>> 9) & 7) * 2e-4;  if (sl > best) { best = sl; bk = 3; } }
        hn = hh[i - 1];     if (hn < H) { sl = hi - hn + b4 + ((r >>> 12) & 7) * 2e-4;          if (sl > best) { best = sl; bk = 4; } }
        hn = hh[i - W - 1]; if (hn < H) { sl = (hi - hn) * DIAG + b5 + ((r >>> 15) & 7) * 2e-4; if (sl > best) { best = sl; bk = 5; } }
        hn = hh[i - W];     if (hn < H) { sl = hi - hn + b6 + ((r >>> 18) & 7) * 2e-4;          if (sl > best) { best = sl; bk = 6; } }
        hn = hh[i - W + 1]; if (hn < H) { sl = (hi - hn) * DIAG + b7 + ((r >>> 21) & 7) * 2e-4; if (sl > best) { best = sl; bk = 7; } }
      }
      if (bk < 0) { if (!stir) act[i] = 0; continue; }
      r ^= r << 13; r ^= r >>> 17; r ^= r << 5;
      if (((r >>> 8) & 0xffff) * (1 / 65536) > (0.25 + (best - REPOSE) * 0.6) * eager) continue;   // grains hesitate: this is where chance lives
      const n = i + OFF[bk], hn = hh[n];
      st[n * H + hn] = st[i * H + hi - 1];
      sp[n] = (hi === 1 && hn === 0) ? sp[i] : 0; sp[i] = 0;
      hh[n] = hn + 1; hh[i] = hi - 1; arr[n] = sid;
      if (!stir) { wake(x, y); wake(x + DX[bk], y + DY[bk]); }
      moved++;
    }
  }
  seed = r;
  if (moved) dirty = true;
  return moved;
}

// ---------------------------------------------------------------- flinging
// When the tray is tilted steeper than the gentle range, grains lying alone on the bare tray are
// thrown: they travel many cells per frame. Each thrown grain keeps its own sideways lean
// (spread), so a pile thrown from a corner opens into a fan instead of a single line.
// Grains still inside a pile leave it at the normal speed, one after another, which is what
// strings them out along the way.
function fling(steps) {
  const ang = Math.atan2(S.tiltY, S.tiltX);
  let cnt = 0;
  for (let i = 0; i < NX * NY; i++) if (h[i] === 1 && !glue[i]) flying[cnt++] = i;
  // with very many grains in the air, take fewer steps and let each grain be surer to move in each of them
  const fewer = Math.max(6, Math.min(steps, Math.floor(700000 / (cnt + 1)))), sure = Math.min(1, 0.5 * steps / fewer);
  steps = fewer;
  for (let s = 0; s < steps; s++) {
    for (let j = 0; j < cnt; j++) {
      const i = flying[j];
      if (i < 0 || rnd() >= sure) continue;
      let r = spread[i];
      if (!r) r = (((rnd() * 200) | 0) - 100) || 1;
      const a = ang + r * 0.0061;                                 // lean of up to 35 degrees to either side
      const k = ((Math.floor(a * 1.2732395 + rnd()) % 8) + 8) % 8;
      const x = i % NX, y = (i / NX) | 0, nx = x + DX[k], ny = y + DY[k];
      if (nx < 0 || ny < 0 || nx >= NX || ny >= NY || h[ny * NX + nx]) { flying[j] = -1; continue; }   // hit a wall or other sand: land here
      const n = ny * NX + nx;
      stack[n * H] = stack[i * H]; h[n] = 1; h[i] = 0;
      spread[n] = r; spread[i] = 0;
      wake(x, y); wake(nx, ny);
      flying[j] = n;
    }
  }
  if (cnt) dirty = true;
}

function addGrain(x, y) {
  if (x < 0 || y < 0 || x >= NX || y >= NY) return;
  const i = y * NX + x;
  if (h[i] >= H) return;
  stack[i * H + h[i]] = S.color * 8 + ((rnd() * 8) | 0);
  h[i]++; wake(x, y); dirty = true;
}

function disc(cx, cy, r, fn) {
  const r2 = r * r;
  for (let y = Math.max(0, Math.floor(cy - r)); y <= Math.min(NY - 1, Math.ceil(cy + r)); y++)
    for (let x = Math.max(0, Math.floor(cx - r)); x <= Math.min(NX - 1, Math.ceil(cx + r)); x++)
      if ((x - cx) * (x - cx) + (y - cy) * (y - cy) <= r2) fn(y * NX + x, x, y);
}

function applyTool(ax, ay, bx, by) {
  const r = S.radius;
  if (S.tool === 'pour') {
    for (let g = 0; g < S.flow; g++) {
      const t = rnd(), a = rnd() * 6.2832, d = r * rnd();   // denser in the middle
      addGrain(Math.round(ax + (bx - ax) * t + Math.cos(a) * d), Math.round(ay + (by - ay) * t + Math.sin(a) * d));
    }
    return;
  }
  const len = Math.hypot(bx - ax, by - ay), steps = Math.max(1, Math.ceil(len / Math.max(1, r * 0.5)));
  for (let s = 0; s <= steps; s++) {
    const cx = ax + (bx - ax) * s / steps, cy = ay + (by - ay) * s / steps;
    if (S.tool === 'glue') disc(cx, cy, r, i => { if (h[i]) glue[i] = h[i]; });
    else if (S.tool === 'unglue') disc(cx, cy, r, (i, x, y) => { if (glue[i]) { glue[i] = 0; wake(x, y); } });
    else if (S.tool === 'carve') {
      // scraping strength: 70 takes about one grain from every third cell per pass; 100 about twice as much; low values barely graze
      const take = 0.35 * (S.carve / 70) * (S.carve / 70);
      disc(cx, cy, r, (i, x, y) => {
        let n = Math.floor(take) + (Math.random() < take % 1 ? 1 : 0);
        n = Math.min(n, h[i] - glue[i]);
        if (n > 0) { h[i] -= n; wake(x, y); }
      });
    }
  }
  dirty = true;
}

// ---------------------------------------------------------------- the tray itself: shape, size, colour
// A tray has a shape (square, wide, tall) and a size. On the table it always takes the same room,
// so a larger tray means more, finer grains. All sizes of one name hold about the same number of cells.
let page={title:'Untitled',width:2048,height:2048};
const SHAPES = { square: 1, wide: 1.5, tall: 2 / 3 };
const SIZES = { small: 300, medium: 400, large: 520 };          // side of the square tray of that size, in cells
const GROUNDS = ['#1f1f1f', '#17233b', '#3b2a20', '#22332a', '#8d8c86', '#efe9da'];
const cellsFor = (shape, size) => {
  const a = SHAPES[shape] || page.width/page.height, s = SIZES[size];
  return [Math.round(s * Math.sqrt(a) / 4) * 4, Math.round(s / Math.sqrt(a) / 4) * 4];
};
// swap the tray for another one; the picture is kept, centred, and cut off where the new tray is smaller
function changeTray(shape, size) {
  const [nx, ny] = cellsFor(shape, size);
  if(shape!==S.shape && SHAPES[shape]){
    const long=Math.max(page.width,page.height),a=SHAPES[shape];
    page.width=Math.round(long*Math.min(1,a)); page.height=Math.round(long/Math.max(1,a));
  }
  S.shape = shape; S.size = size;
  if (nx !== NX || ny !== NY) {
    const old = { NX, NY, h, glue, stack };
    makeTray(nx, ny);
    const ox = Math.floor((old.NX - NX) / 2), oy = Math.floor((old.NY - NY) / 2);
    for (let y = 0; y < NY; y++) {
      const sy = y + oy; if (sy < 0 || sy >= old.NY) continue;
      for (let x = 0; x < NX; x++) {
        const sx = x + ox; if (sx < 0 || sx >= old.NX) continue;
        const i = y * NX + x, j = sy * old.NX + sx;
        h[i] = old.h[j]; glue[i] = old.glue[j];
        for (let k = 0; k < h[i]; k++) stack[i * H + k] = old.stack[j * H + k];
      }
    }
  }
  active.fill(1); fitTray(); markSlip(); dirty = true;
}

// ---------------------------------------------------------------- undo
// A snapshot is a full copy of the tray, about 18 MB for a large one. The copies are kept and written over
// in turn, so starting a stroke does not ask the browser for fresh memory each time.
const history = [], spare = [];
function snapshot() {
  let s = history.length >= 5 ? history.shift() : spare.pop();
  if (!s || s.h.length !== h.length) s = { h: new Uint8Array(h.length), glue: new Uint8Array(h.length), stack: new Uint8Array(stack.length) };
  s.page={...page}; s.NX = NX; s.NY = NY; s.shape = S.shape; s.size = S.size; s.bg = S.bg;
  s.h.set(h); s.glue.set(glue); s.stack.set(stack);
  history.push(s);
}
function undo() {
  const s = history.pop(); if (!s) return;
  if (s.NX !== NX || s.NY !== NY) makeTray(s.NX, s.NY);
  h.set(s.h); glue.set(s.glue); stack.set(s.stack);
  page={...s.page}; S.shape = s.shape; S.size = s.size; S.bg = s.bg;
  if (spare.length < 2) spare.push(s);
  active.fill(1); fitTray(); markSlip(); dirty = true;
}

// ---------------------------------------------------------------- keeping the work
// A work is stored as: the tray (cells, shape, size, colour), how high each cell is, how much of it is
// glued, the sand colours in use, and every grain in order. It is saved to a .sand file on request, and
// also kept by the app every few seconds so that closing and reopening brings the picture back.
function packWork() {
  let total = 0;
  for (let i = 0; i < NX * NY; i++) total += h[i];
  const grains = new Uint8Array(total);
  for (let i = 0, o = 0; i < NX * NY; i++) for (let k = 0; k < h[i]; k++) grains[o++] = stack[i * H + k];
  return { page:{...page}, lamp:{...lampAt}, NX, NY, shape: S.shape, size: S.size, bg: S.bg, palette: palette.slice(), h: h.slice(), glue: glue.slice(), grains };
}
function unpackWork(w) {
  if (!validWork(w)) return false;
  page=describe(w,page.title);
  if(w.lamp && isFinite(w.lamp.x)&&isFinite(w.lamp.y)) lampAt={x:+w.lamp.x,y:+w.lamp.y};
  const nx = w.NX || w.N, ny = w.NY || w.N;                       // older files only knew a square tray
  if (!nx || !ny || w.h.length !== nx * ny) return false;
  makeTray(nx, ny);
  const a = nx / ny, area = Math.sqrt(nx * ny);
  S.shape = (['square','wide','tall','custom'].includes(w.shape)&&w.shape) || (a > 1.2 ? 'wide' : a < 0.83 ? 'tall' : 'square');
  S.size = (['small','medium','large'].includes(w.size)&&w.size) || (area < 350 ? 'small' : area > 460 ? 'large' : 'medium');
  S.bg = w.bg || '#1f1f1f';
  palette = w.palette.slice(); S.color=Math.min(S.color,palette.length-1); buildLut(); renderSwatches();
  for (let i = 0, o = 0; i < NX * NY; i++) {
    const hi = w.h[i], keep = Math.min(hi, H);
    for (let k = 0; k < hi; k++, o++) if (k < H) stack[i * H + k] = w.grains[o];
    h[i] = keep; glue[i] = Math.min(w.glue[i], keep);
  }
  active.fill(1); fitTray(); markSlip(); dirty = true;
  return true;
}
function workToFile() {
  const w = packWork();
  const head = new TextEncoder().encode(JSON.stringify({ page:w.page, lamp:w.lamp, NX, NY, shape: w.shape, size: w.size, bg: w.bg, palette: w.palette, grains: w.grains.length }));
  return new Blob([new Uint32Array([head.length]), head, w.h, w.glue, w.grains]);
}
async function fileToWork(file) {
  if(file.size<5||file.size>73000000) throw Error('Invalid file size');
  const buf = await file.arrayBuffer();
  const n = new Uint32Array(buf.slice(0, 4))[0];
  if(n>65536||n+4>buf.byteLength)throw Error('Bad header');
  const head = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 4, n)));
  const nx = head.NX || head.N, ny = head.NY || head.N;
  if(!Number.isInteger(head.grains)||head.grains<0||4+n+2*nx*ny+head.grains!==buf.byteLength) throw Error('Damaged file');
  let o = 4 + n;
  const part = len => { const a = new Uint8Array(buf.slice(o, o + len)); o += len; return a; };
  return { page:head.page, lamp:head.lamp, NX: nx, NY: ny, shape: head.shape, size: head.size, bg: head.bg, palette: head.palette, h: part(nx * ny), glue: part(nx * ny), grains: part(head.grains) };
}
const shelf = new Promise(done => {
  try {
    const req=indexedDB.open('sand-glue-studio',1);
    req.onupgradeneeded=()=>{for (const key of ['work','recent']) req.result.createObjectStore(key)};
    req.onsuccess=()=>done(req.result);
    req.onerror=req.onblocked=()=>done(null);
  } catch { done(null) }
});
let changes=0, kept=-1, docId=null, waitForStore=null, notifyTimer;
function message(text) {
  const item=$('studioToast');
  clearTimeout(notifyTimer);
  item.textContent=text; item.hidden=false;
  notifyTimer=setTimeout(()=>item.hidden=true,4800);
}
function readStore(db, store, key) {
  return new Promise((resolve,reject)=>{
    const table=db.transaction(store).objectStore(store);
    const req=key ? table.get(key) : table.getAll();
    req.onsuccess=()=>resolve(req.result); req.onerror=()=>reject(req.error);
  });
}
function previewPhoto() {
  const image=document.createElement('canvas'), scale=480/Math.max(canvas.width,canvas.height);
  image.width=Math.round(canvas.width*scale); image.height=Math.round(canvas.height*scale);
  const ctx=image.getContext('2d'); ctx.imageSmoothingQuality='high';
  ctx.drawImage(canvas,0,0,image.width,image.height);
  return image.toDataURL('image/jpeg',.84);
}
async function keepWork() {
  if (!docId || kept===changes) return true;
  if (waitForStore) {if(!await waitForStore)return false; return keepWork()}
  const db=await shelf;
  if (!db) return false;
  const id=docId, version=changes;
  if (!id) return true;
  waitForStore=new Promise((resolve,reject)=>{
    const content=packWork();
    draw(false);
    const thumb=previewPhoto();
    if (S.tool==='glue'||S.tool==='unglue'||S.showGlue) draw(true);
    const tx=db.transaction(['work','recent'],'readwrite');
    tx.oncomplete=()=>{if (id===docId) kept=version; resolve(true)};
    tx.onabort=()=>reject(tx.error);
    tx.objectStore('work').put(content,id);
    tx.objectStore('recent').put({id,...page,thumb,time:Date.now()},id);
  }).catch(()=>false).finally(()=>{waitForStore=null});
  return waitForStore;
}
function validDimensions(w,h) {
  return [w,h].every(n=>Number.isInteger(n)&&n>=256&&n<=4096)&&w<=h*4&&h<=w*4;
}
const isHex=value=>typeof value==='string' && /^#[\da-f]{6}$/i.test(value);
function validWork(data) {
  if(!data) return false;
  const w=data.NX||data.N,h=data.NY||data.N;
  if (![w,h].every(n=>Number.isInteger(n)&&n>=1&&n<=2048)||w*h>1050000) return false;
  if (data.h?.length!==w*h||data.glue?.length!==w*h||!Array.isArray(data.palette)||!data.palette.length||data.palette.length>32||!data.palette.every(isHex)) return false;
  if(data.bg && !isHex(data.bg))return false;
  let total=0;
  for(let i=0;i<w*h;i++)total+=data.h[i];
  return total===data.grains?.length;
}
function describe(data, fallback) {
  const m=data.page||{},w=data.NX||data.N,h=data.NY||data.N;
  const scale=Math.min(4,4096/Math.max(w,h));
  const title=(typeof m.title==='string'&&m.title.trim()||fallback||'Untitled').slice(0,70);
  if(validDimensions(m.width,m.height)&&Math.abs(m.width/m.height*h/w-1)<.04)
    return {title,width:m.width,height:m.height};
  return {title,width:Math.max(1,Math.round(w*scale)),height:Math.max(1,Math.round(h*scale))};
}
function fileName() {
  return page.title.replace(/[<>:"/\\|?*\x00-\x1f]/g,'-').replace(/[. ]+$/,'').slice(0,70)||'Untitled';
}
function applySamples(now,end=false) {
  const p=pointer;
  if(!p) return;
  p.units+=Math.max(0,Math.min(now-p.stamp,100))*.06;
  p.stamp=now;
  let count=Math.floor(p.units+1e-7);
  p.units-=count;
  if (end && !count && (!p.drawn || p.x!==p.px || p.y!==p.py)) count=1;
  for(let k=count;k>0;k--){
    const x=p.px+(p.x-p.px)/k,y=p.py+(p.y-p.py)/k;
    applyTool(p.px,p.py,x,y);p.px=x;p.py=y;p.drawn=true;
  }
}

// hand a file to the person: with a proper "save as" window where there is one, as a download otherwise
async function giveFile(blob, name, description, ext, mime) {
  if (window.showSaveFilePicker) {
    try {
      const fh = await showSaveFilePicker({ suggestedName: name, types: [{ description, accept: { [mime]: [ext] } }] });
      const out = await fh.createWritable(); await out.write(blob); await out.close();
      return;
    } catch (e) { if (e.name === 'AbortError') return; }
  }
  const a = document.createElement('a'); a.href = URL.createObjectURL(blob); a.download = name; a.click(); setTimeout(()=>URL.revokeObjectURL(a.href),60000);
}

// ---------------------------------------------------------------- drawing (WebGL)
const canvas = document.getElementById('c');
const gl = canvas.getContext('webgl', { preserveDrawingBuffer: true, antialias: false });
const VS = `attribute vec2 a; varying vec2 vUv;
void main(){ vUv = vec2(a.x*.5+.5, .5-a.y*.5); gl_Position = vec4(a,0.,1.); }`;
const FS = `precision highp float;
varying vec2 vUv;
uniform sampler2D uTex, uGlue, uH;
uniform vec2 uN;
uniform float uRelief, uShowGlue, uHmax;
uniform vec2 uLdir;
uniform vec3 uBg;
// height of the sand at a point, in grains. The heights live in a texture of their own that the graphics card
// blends between cells by itself: one read here, where blending by hand took four.
float hAt(vec2 p){ return texture2D(uH, p/uN).r * 255./3.; }
float hash(vec2 p){ return fract(sin(dot(p, vec2(127.1,311.7))) * 43758.5453); }
float noise(vec2 p){
  vec2 i = floor(p), f = fract(p); f = f*f*(3.-2.*f);
  return mix(mix(hash(i), hash(i+vec2(1.,0.)), f.x), mix(hash(i+vec2(0.,1.)), hash(i+vec2(1.,1.)), f.x), f.y);
}
void main(){
  vec2 p = vUv * uN;
  vec4 t = texture2D(uTex, vUv);
  float s = uRelief * .5;                       // how tall one grain is, in cells
  float h0 = hAt(p);
  float dx = hAt(p+vec2(1.,0.)) - hAt(p-vec2(1.,0.));
  float dy = hAt(p+vec2(0.,1.)) - hAt(p-vec2(0.,1.));
  vec3 n = normalize(vec3(-dx*s, -dy*s, 1.));
  vec3 L = normalize(vec3(uLdir, .75));
  float diff = dot(n, L) / L.z;
  float sh = 0.;                                // shadow cast by taller sand toward the light
  for (int i = 1; i <= 8; i++) {
    float d = float(i) * 2.25;
    float occ = hAt(p + uLdir*d)*s - (h0*s + d*.75);
    sh = max(sh, smoothstep(0., 1.5, occ));
  }
  float light = (.45 + .55*clamp(diff, 0., 1.9)) * (1. - .5*sh);
  float grain = hash(floor(gl_FragCoord.xy));
  vec3 col;
  if (t.a > 0.) col = t.rgb * (.92 + .16*grain) * (.94 + .12*h0/uHmax);
  else {                                        // the bare tray: a little uneven, with a fine tooth
    float cloud = noise(p * .03) * .55 + noise(p * .11) * .3 + noise(p * .45) * .15;
    float amp = mix(.42, .09, dot(uBg, vec3(.3, .59, .11)));   // a pale tray shows its unevenness much more, so it gets less
    col = uBg * (1. - amp*.5 + amp*cloud) * (.94 + .12*grain);
  }
  col *= light;
  float edge = min(min(vUv.x, 1.-vUv.x) * uN.x, min(vUv.y, 1.-vUv.y) * uN.y) / max(uN.x, uN.y);
  col *= .62 + .38*smoothstep(0., .028, edge);  // the rim of the frame shades the edge of the tray
  float g = texture2D(uGlue, vUv).r;
  if (uShowGlue > .5 && g > .4) {
    float stripe = step(.5, fract((gl_FragCoord.x + gl_FragCoord.y) / 7.));
    col = mix(col, vec3(.72,.9,1.), .12 + .16*stripe);
  }
  gl_FragColor = vec4(col, 1.);
}`;
function shader(type, src) {
  const s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s);
  if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s));
  return s;
}
const prog = gl.createProgram();
gl.attachShader(prog, shader(gl.VERTEX_SHADER, VS)); gl.attachShader(prog, shader(gl.FRAGMENT_SHADER, FS));
gl.linkProgram(prog); gl.useProgram(prog);
gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]), gl.STATIC_DRAW);
const aLoc = gl.getAttribLocation(prog, 'a');
gl.enableVertexAttribArray(aLoc); gl.vertexAttribPointer(aLoc, 2, gl.FLOAT, false, 0, 0);
const U = n => gl.getUniformLocation(prog, n);
function makeTex(unit) {
  const t = gl.createTexture(); gl.activeTexture(gl.TEXTURE0 + unit); gl.bindTexture(gl.TEXTURE_2D, t);
  for (const p of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_2D, p, gl.NEAREST);
  for (const p of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T]) gl.texParameteri(gl.TEXTURE_2D, p, gl.CLAMP_TO_EDGE);
  return t;
}
makeTex(0); makeTex(1);
{ makeTex(2); for (const p of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_2D, p, gl.LINEAR); }   // heights: blended between cells
gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
gl.uniform1i(U('uTex'), 0); gl.uniform1i(U('uGlue'), 1); gl.uniform1i(U('uH'), 2);
gl.uniform1f(U('uHmax'), H);

function resize() {
  // no more than 1.5 screen pixels per point, and no more than 1300 across: beyond that the picture gets no finer, only slower
  const k = Math.min(window.devicePixelRatio || 1, 1.5, 1300 / Math.max(canvas.clientWidth, canvas.clientHeight, 1));
  const w = Math.round(canvas.clientWidth * k), hgt = Math.round(canvas.clientHeight * k);
  if (canvas.width !== w || canvas.height !== hgt) { canvas.width = w; canvas.height = hgt; dirty = true; }
}
function draw(withGlue) {
  for (let i = 0, o = 0; i < NX * NY; i++, o += 4) {
    const hi = h[i];
    if (hi) {
      const c = stack[i * H + hi - 1] * 3;
      texData[o] = lut[c]; texData[o + 1] = lut[c + 1]; texData[o + 2] = lut[c + 2]; texData[o + 3] = 255;
      glueData[i] = glue[i] >= hi ? 255 : 0; heightData[i] = hi * 3;
    } else { texData[o + 3] = 0; glueData[i] = 0; heightData[i] = 0; }
  }
  gl.activeTexture(gl.TEXTURE0);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, NX, NY, 0, gl.RGBA, gl.UNSIGNED_BYTE, texData);
  gl.activeTexture(gl.TEXTURE1);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.LUMINANCE, NX, NY, 0, gl.LUMINANCE, gl.UNSIGNED_BYTE, glueData);
  gl.activeTexture(gl.TEXTURE2);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.LUMINANCE, NX, NY, 0, gl.LUMINANCE, gl.UNSIGNED_BYTE, heightData);
  const a = S.light * Math.PI / 180, bg = rgbOf(S.bg);
  gl.uniform2f(U('uN'), NX, NY);
  gl.uniform3f(U('uBg'), bg[0] / 255, bg[1] / 255, bg[2] / 255);
  gl.uniform2f(U('uLdir'), Math.cos(a), Math.sin(a));
  gl.uniform1f(U('uRelief'), S.relief);
  gl.uniform1f(U('uShowGlue'), withGlue ? 1 : 0);
  gl.viewport(0, 0, canvas.width, canvas.height);
  gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
}

// The browser's own "drag this picture away" must never start: it steals the gesture from a knob,
// the tilt handle or the lamp halfway through, and shows a floating copy of the picture.
addEventListener('dragstart', e => e.preventDefault());
addEventListener('selectstart', e => {if (!e.target.closest('#studio')) e.preventDefault()});

// ---------------------------------------------------------------- the tray on the table
const $ = id => document.getElementById(id);
const stage = $('stage'), tray = $('tray'), lamp = $('lamp');
function fitTray() {
  const s = stage.getBoundingClientRect(), a = page.width / page.height;
  $('save').dataset.name='export PNG · '+page.width+' × '+page.height;
  const w = Math.max(120, Math.min(s.width - 170, (s.height - 100) * a));
  tray.style.width = w + 'px';
  canvas.style.aspectRatio = page.width + ' / ' + page.height;
  placeLamp();
}

// The lamp stands outside the tray. Its direction from the tray is where the light comes from;
// its distance sets how low the light is, which is how deep the relief looks.
let lampAt = { x: -1.22, y: -1.22 };         // in half-tray widths / heights from the tray's centre
function placeLamp() {
  const s = stage.getBoundingClientRect(), hw = tray.offsetWidth / 2, hh = tray.offsetWidth * page.height / page.width / 2;
  const far = Math.max(Math.abs(lampAt.x), Math.abs(lampAt.y));
  if (far < 1.12) { const k = 1.12 / (far || 1); lampAt.x *= k; lampAt.y *= k; }          // never over the sand
  const mx = (s.width / 2 - 18) / hw, my = (s.height / 2 - 18) / hh;                      // stay on the table
  lampAt.x = Math.max(-mx, Math.min(mx, lampAt.x)); lampAt.y = Math.max(-my, Math.min(my, lampAt.y));
  lamp.style.left = s.width / 2 + lampAt.x * hw + 'px'; lamp.style.top = s.height / 2 + lampAt.y * hh + 'px';
  S.light = Math.atan2(lampAt.y * hh, lampAt.x * hw) * 180 / Math.PI;
  S.relief = Math.max(0.3, Math.min(3, 0.4 + (Math.max(Math.abs(lampAt.x), Math.abs(lampAt.y)) - 1.05) * 4.7));
  dirty = true;
}
let lampDown = false;
lamp.addEventListener('pointerdown', e => { lamp.setPointerCapture(e.pointerId); lampDown = true; });
lamp.addEventListener('pointermove', e => {
  if (!lampDown) return;
  const s = stage.getBoundingClientRect(), hw = tray.offsetWidth / 2, hh = tray.offsetWidth * page.height / page.width / 2;
  lampAt = { x: (e.clientX - s.left - s.width / 2) / hw, y: (e.clientY - s.top - s.height / 2) / hh };
  placeLamp();
});
const lampUp = () => { lampDown = false; };
lamp.addEventListener('pointerup', lampUp); lamp.addEventListener('pointercancel', lampUp);
addEventListener('resize', fitTray);

// ---------------------------------------------------------------- hands on the tray
let pointer = null;   // {x, y, px, py} in cells while the hand is down
const toCell = e => ({ x: e.offsetX / canvas.clientWidth * NX, y: e.offsetY / canvas.clientHeight * NY });

// The tool in use travels with the pointer over the tray, as a 32 px copy of its icon. `tip` is the point of the
// icon that does the work, as a share of the icon's width and height; that point sits exactly on the pointer.
// `work` is the small movement the icon makes while the button is held.
const TOOLS = {
  pour:   { src: 'icons/01-pour.svg',   w: 32, h: 32, tip: [0.845, 0.885], work: 'rotate(-8deg)' },        // the lowest falling grain: where the sand lands
  glue:   { src: 'icons/02-glue.svg',   w: 32, h: 32, tip: [0.138, 0.940], work: 'scale(.9)' },             // the tip of the drop under the nozzle
  unglue: { src: 'icons/03-unglue.svg', w: 32, h: 32, tip: [0.500, 0.560], work: 'scale(.9)' },             // the middle of the crossed-out drop
  carve:  { src: 'icons/04-scrape.svg', w: 32, h: 32, tip: [0.215, 0.790], work: 'translate(-1px, 1px)' },  // the middle of the blade's edge
};
const hand = $('hand'), handImg = hand.firstChild, ring = $('ring');
function dressHand() {
  const t = TOOLS[S.tool];
  if (handImg.getAttribute('src') !== t.src) handImg.src = t.src;
  handImg.style.transformOrigin = t.tip[0] * 100 + '% ' + t.tip[1] * 100 + '%';
  handImg.style.transform = pointer ? t.work : '';
}
function moveHand(e) {
  const t = TOOLS[S.tool];
  hand.style.transform = `translate(${e.clientX - t.tip[0] * t.w}px, ${e.clientY - t.tip[1] * t.h}px)`;
  const d = 2 * S.radius / NX * canvas.clientWidth;
  ring.style.width = ring.style.height = d + 'px';
  ring.style.transform = `translate(${e.clientX - d / 2}px, ${e.clientY - d / 2}px)`;
}
let overTray = false;
const holding = () => document.body.classList.toggle('holding', overTray || !!pointer);
canvas.addEventListener('pointerenter', e => { overTray = true; dressHand(); moveHand(e); holding(); });
canvas.addEventListener('pointerleave', () => { overTray = false; holding(); });
canvas.addEventListener('pointerdown', e => {
  if(e.button!==0 || pointer)return;
  canvas.setPointerCapture(e.pointerId); snapshot();
  const c = toCell(e); pointer = { x: c.x, y: c.y, px: c.x, py: c.y, id:e.pointerId, units:0, stamp:performance.now(),drawn:false };
  dressHand(); moveHand(e); holding();
});
canvas.addEventListener('pointermove', e => {
  moveHand(e);
  if (pointer && pointer.id===e.pointerId) { const c = toCell(e); pointer.x = c.x; pointer.y = c.y; }
});
const lift = e => { if(!pointer || (e && pointer.id!==e.pointerId))return;
  if(e?.type==='pointerup'){const c=toCell(e);pointer.x=c.x;pointer.y=c.y}
  applySamples(performance.now(),true);pointer = null; dressHand(); holding(); };
canvas.addEventListener('pointerup', lift); canvas.addEventListener('pointercancel', lift);

// ---------------------------------------------------------------- tilt
// The ring covers the gentle range. The outer part of a drag uses any remaining angle.
const PAD_REACH = 1.7, DEGREES = 5;
const pad = $('pad'), dot = $('dot');
const limitInput = $('maxTilt'), tiltKey = 'sand-glue.maxTilt';
let maxTilt, gentleTilt, padDown = false, padX = 0, padY = 0;
function padToTilt(distance) {
  const extra = Math.max(0, Math.min(1, (distance - 1) / (PAD_REACH - 1)));
  return Math.min(1, distance) * gentleTilt + extra * (maxTilt - gentleTilt);
}
function tiltToPad(m) {
  if (!maxTilt) return 0;
  if (maxTilt === gentleTilt || m <= gentleTilt) return Math.min(1, m / gentleTilt);
  return 1 + (m - gentleTilt) / (maxTilt - gentleTilt) * (PAD_REACH - 1);
}
function padTilt() {
  const l = Math.hypot(padX, padY), scale = l ? padToTilt(l) / l : 0;
  S.targetX = padX * scale; S.targetY = padY * scale;
}
function padMove(e) {
  const r = pad.getBoundingClientRect();
  padX = (e.clientX - r.left) / r.width * 2 - 1;
  padY = (e.clientY - r.top) / r.height * 2 - 1;
  padTilt();
}
pad.addEventListener('pointerdown', e => {
  if (!maxTilt || padDown || e.button !== 0) return;
  pad.setPointerCapture(e.pointerId); padDown = true; snapshot(); padMove(e);
});
pad.addEventListener('pointermove', e => { if (padDown) padMove(e); });
const padUp = () => { padDown = false; S.targetX = S.targetY = 0; };
pad.addEventListener('pointerup', padUp); pad.addEventListener('pointercancel', padUp);

const keys = new Set();
const TILT_KEYS = { w: [0, -1], s: [0, 1], a: [-1, 0], d: [1, 0], arrowup: [0, -1], arrowdown: [0, 1], arrowleft: [-1, 0], arrowright: [1, 0] };
let hard = false;                            // Shift held: tilt hard enough to throw
function keyTilt() {
  let x = 0, y = 0;
  for (const k of keys) { x += TILT_KEYS[k][0]; y += TILT_KEYS[k][1]; }
  const l = Math.hypot(x, y) || 1, m = hard ? maxTilt : gentleTilt * 0.8;
  S.targetX = x / l * m; S.targetY = y / l * m;
}
function showTilt() {
  const m = Math.hypot(S.tiltX, S.tiltY);
  tray.style.transform = m ? 'rotate3d(' + (-S.tiltY) + ',' + S.tiltX + ',0,' + (m * DEGREES) + 'deg)' : '';
  const scale = m ? tiltToPad(m) * 50 / m : 0;
  dot.style.left = 50 + S.tiltX * scale + '%';
  dot.style.top = 50 + S.tiltY * scale + '%';
}
function updateLimit() {
  const degrees = limitInput.valueAsNumber;
  maxTilt = degrees / DEGREES;
  gentleTilt = Math.min(PRESET_TILT, maxTilt);
  $('maxTiltV').textContent = degrees + '°';
  limitInput.style.setProperty('--fill', degrees / 60 * 100 + '%');
  limitInput.setAttribute('aria-valuetext', degrees + ' degrees');
  pad.setAttribute('aria-disabled', String(!degrees));
  pad.dataset.name = !degrees ? 'tray locked · increase Max tilt to move' :
    degrees <= 12 ? 'gentle tilt · W A S D · increase Max tilt above 12° to throw' :
    'tilt the tray · W A S D · pull past the ring, or hold Shift, to throw';
  if (padDown) padTilt(); else keyTilt();
  const m = Math.hypot(S.tiltX, S.tiltY);
  if (m > maxTilt) {
    S.tiltX *= maxTilt / m; S.tiltY *= maxTilt / m;
    active.fill(1); dirty = true;
  }
  showTilt();
}
try {
  const saved = localStorage.getItem(tiltKey);
  if (saved !== null && /^(?:[0-9]|[1-5][0-9]|60)$/.test(saved)) limitInput.value = saved;
} catch {}
updateLimit();
limitInput.addEventListener('input', () => {
  updateLimit();
  try { localStorage.setItem(tiltKey, limitInput.value); } catch {}
});
limitInput.addEventListener('pointerup', () => limitInput.blur());
addEventListener('keydown', e => {
  const k = e.key.toLowerCase();
  if (e.target === limitInput && k.startsWith('arrow')) return;
  if (k === 'z') { undo(); return; }
  if (k === 'shift') { hard = true; if (keys.size) keyTilt(); return; }
  if (k === 'escape') { showSlip(false); return; }
  if (e.repeat) return;
  if (TILT_KEYS[k]) { if (maxTilt && !keys.size) snapshot(); keys.add(k); keyTilt(); e.preventDefault(); }
  else if (k === 'g') { S.showGlue = !S.showGlue; dirty = true; }
  else if ('1234'.includes(k)) setTool(['pour', 'glue', 'unglue', 'carve'][+k - 1]);
});
addEventListener('keyup', e => {
  const k = e.key.toLowerCase();
  if (k === 'shift') { hard = false; if (keys.size) keyTilt(); return; }
  if (keys.delete(k)) keyTilt();
});

// ---------------------------------------------------------------- tools, cups, knobs
function setTool(t) {
  S.tool = t;
  document.querySelectorAll('#tools button').forEach(b => b.classList.toggle('on', b.dataset.tool === t));
  dressHand(); knobs.forEach(k => k()); dirty = true;          // glue marks show while the glue or the eraser is held
}
document.querySelectorAll('#tools button').forEach(b => b.onclick = () => setTool(b.dataset.tool));

function renderSwatches() {
  const box = $('swatches'); box.innerHTML = '';
  palette.forEach((hex, i) => {
    const b = document.createElement('button'); b.className = 'sw' + (i === S.color ? ' on' : ''); b.dataset.name = 'sand';
    b.innerHTML = `<i style="background:${hex}"></i>`;
    b.onclick = () => { S.color = i; setTool('pour'); renderSwatches(); };
    box.appendChild(b);
  });
  const add = document.createElement('label'); add.className = 'sw'; add.id = 'addColor'; add.dataset.name = 'add a colour';
  add.innerHTML = '<svg viewBox="0 0 14 14" width="14" height="14"><path d="M7 2v10M2 7h10"/></svg><input type="color" value="#7d5ba6">';
  add.querySelector('input').onchange = e => {
    if (palette.length >= 32) return;
    palette.push(e.target.value); buildLut(); S.color = palette.length - 1; setTool('pour'); renderSwatches();
  };
  box.appendChild(add);
}

function slider(id, key, scale) {
  const el = $(id), out = $(id + 'V') || $('flowV');
  el.oninput = () => { S[key] = el.value * scale; out.textContent = el.value; dirty = true; };
  S[key] = el.value * scale;
}
slider('radius', 'radius', 1); slider('flow', 'flow', 1); slider('carve', 'carve', 1);

// A knob is a ring with a pointer that turns. The left one is the size of the mark. The right one is "how much":
// how much sand runs out, or, with the scraper in hand, how hard it scrapes. The pointer sweeps from the first
// tick to the last (130 degrees either side of straight up).
const knobs = [];
document.querySelectorAll('.knob').forEach(k => {
  const input = () => $(k.dataset.for === 'flow' && S.tool === 'carve' ? 'carve' : k.dataset.for);
  const dial = k.querySelector('.dial');
  const show = () => {
    const el = input();
    dial.style.transform = `rotate(${-130 + 260 * (el.value - el.min) / (el.max - el.min)}deg)`;
    k.classList.toggle('off', k.dataset.for === 'flow' && (S.tool === 'glue' || S.tool === 'unglue'));
  };
  const set = v => { const el = input(); el.value = Math.round(Math.min(el.max, Math.max(el.min, v))); el.oninput(); show(); };
  let from = null;
  k.addEventListener('pointerdown', e => { k.setPointerCapture(e.pointerId); from = { x: e.clientX, y: e.clientY, v: +input().value }; input().oninput(); k.classList.add('turning'); });
  k.addEventListener('pointermove', e => { if (from) set(from.v + ((e.clientX - from.x) - (e.clientY - from.y)) * (input().max - input().min) / 140); });
  const drop = () => { from = null; k.classList.remove('turning'); };
  k.addEventListener('pointerup', drop); k.addEventListener('pointercancel', drop);
  let quiet;
  k.addEventListener('wheel', e => {
    e.preventDefault(); const el = input();
    set(+el.value - Math.sign(e.deltaY) * Math.max(1, (el.max - el.min) / 40));
    k.classList.add('turning'); clearTimeout(quiet); quiet = setTimeout(() => k.classList.remove('turning'), 300);
  }, { passive: false });
  knobs.push(show); show();
});
renderSwatches();
dressHand();

// ---------------------------------------------------------------- the slip: choosing the tray
const slip = $('slip');
function markSlip() {
  slip.querySelectorAll('[data-shape]').forEach(b => b.classList.toggle('on', b.dataset.shape === S.shape));
  slip.querySelectorAll('[data-size]').forEach(b => b.classList.toggle('on', b.dataset.size === S.size));
  const box = $('grounds'); box.innerHTML = '';
  const list = GROUNDS.includes(S.bg) ? GROUNDS : GROUNDS.concat(S.bg);
  list.forEach(c => {
    const b = document.createElement('button'); b.dataset.name = 'tray colour'; if (c === S.bg) b.className = 'on';
    b.innerHTML = `<i style="background:${c}; --c:${c}"></i>`;
    b.onclick = () => { snapshot(); S.bg = c; markSlip(); dirty = true; };
    box.appendChild(b);
  });
  const own = document.createElement('label'); own.dataset.name = 'another colour';
  own.innerHTML = `+<input type="color" value="${S.bg}">`;
  own.querySelector('input').onchange = e => { snapshot(); S.bg = e.target.value; markSlip(); dirty = true; };
  box.appendChild(own);
}
function showSlip(on) {
  slip.classList.toggle('show', on); $('trayWord').classList.toggle('on', on);
  if (on) { const r = $('trayWord').getBoundingClientRect(), a = $('actions').getBoundingClientRect(); slip.style.left = Math.max(8, r.left - a.left + r.width / 2 - slip.offsetWidth / 2) + 'px'; }
}
$('trayWord').onclick = e => { e.stopPropagation(); showSlip(!slip.classList.contains('show')); };
slip.addEventListener('pointerdown', e => e.stopPropagation());
addEventListener('pointerdown', e => { if (e.target !== $('trayWord')) showSlip(false); });
slip.querySelectorAll('[data-shape]').forEach(b => b.onclick = () => { snapshot(); changeTray(b.dataset.shape, S.size); });
slip.querySelectorAll('[data-size]').forEach(b => b.onclick = () => { snapshot(); changeTray(S.shape, b.dataset.size); });

// ---------------------------------------------------------------- names
// rest the pointer on a thing for a second and a half and its name appears beside it
const nameTag = $('name');
let named = null, nameTimer = 0;
function nameOf(el) {
  if (el.dataset.for === 'flow') return S.tool === 'carve' ? 'scraping strength' : 'amount of sand';
  return el.dataset.name;
}
function unname() { clearTimeout(nameTimer); named = null; nameTag.classList.remove('show'); }
addEventListener('pointerover', e => {
  const el = e.target.closest ? e.target.closest('[data-name]') : null;
  if (el === named) return;
  unname(); named = el;
  if (!el || e.buttons) return;
  nameTimer = setTimeout(() => {
    nameTag.textContent = nameOf(el);
    const r = el.getBoundingClientRect(), w = nameTag.offsetWidth, hgt = nameTag.offsetHeight;
    const x = Math.max(6, Math.min(innerWidth - w - 6, r.left + r.width / 2 - w / 2));
    const y = r.bottom + 6 + hgt > innerHeight ? r.top - hgt - 6 : r.bottom + 6;
    nameTag.style.transform = `translate(${Math.round(x)}px, ${Math.round(y)}px)`;
    nameTag.classList.add('show');
  }, 1500);
});
addEventListener('pointerdown', unname);
document.documentElement.addEventListener('pointerleave', unname);

// ---------------------------------------------------------------- the row at the bottom
$('undo').onclick = undo;
$('dump').onclick = () => { snapshot(); for (let i = 0; i < NX * NY; i++) if (h[i] > glue[i]) h[i] = glue[i]; active.fill(1); dirty = true; };
$('clear').onclick = () => { snapshot(); h.fill(0); glue.fill(0); dirty = true; };
const examples=SAND_EXAMPLES;
const formats={square:[2048,2048],wide:[2400,1600],tall:[1600,2400]};
const studio=$('studio'), setup=$('setup'), library=$('library');
let working=false,loading=false,lastTouch=0,grain='medium',ground=GROUNDS[0];
const initialPalette=palette.slice(), initialState={...S};
function visiblePage(mode) {
  working=mode==='work';
  studio.hidden=working;
  setup.hidden=mode!=='new'; library.hidden=mode!=='files';
  $('goBack').hidden=setup.hidden;
  $('bench').inert=$('actions').inert=!working;
  $('toFiles').hidden=!working;
  studio.scrollTop=0;
  $('fileMessage').textContent='';
  showSlip(false); unname();
}
function workTile(item,open,showMeta=true) {
  const tile=document.createElement('button');
  tile.className='work';
  const img=new Image(); img.src=item.thumb; img.alt='';
  tile.append(img);
  if(showMeta){
    const meta=document.createElement('div'); meta.className='workMeta';
    const title=document.createElement('b'); title.textContent=item.title;
    const dims=document.createElement('small'); dims.textContent=item.width+' × '+item.height;
    meta.append(title,dims);tile.append(meta);
  }else{
    img.alt=item.title;
  }
  tile.onclick=()=>openDocument(open,item.title,item.id);
  return tile;
}
// The original single-canvas app can still read its own unmodified autosave.
async function previousCanvas() {
  let old;
  try {
    if (indexedDB.databases && !(await indexedDB.databases()).some(info=>info.name==='sand-glue')) return null;
    old=await new Promise((resolve,reject)=>{
      const request=indexedDB.open('sand-glue');
      request.onupgradeneeded=()=>request.transaction.abort();
      request.onerror=()=>reject(request.error);
      request.onsuccess=()=>resolve(request.result);
    });
    const work=await readStore(old,'work','last');
    if (!validWork(work)) return null;
    const picture=document.createElement('canvas');
    picture.width=work.NX||work.N; picture.height=work.NY||work.N;
    const ctx=picture.getContext('2d');
    const pixels=ctx.createImageData(picture.width,picture.height);
    const colors=work.palette.map(rgbOf), bg=rgbOf(work.bg||'#1f1f1f');
    for(let i=0,n=0;i<work.h.length;i++) {
      n+=work.h[i];
      const color=work.h[i] ? colors[work.grains[n-1]>>3]||bg : bg;
      pixels.data.set(color,i*4);
      pixels.data[i*4+3]=255;
    }
    ctx.putImageData(pixels,0,0);
    const item={id:'legacy-last',...describe(work,'Previous canvas'),thumb:picture.toDataURL('image/jpeg',.85)};
    return workTile(item,()=>work);
  } catch { return null }
  finally { old?.close() }
}
async function showFiles() {
  visiblePage('files'); docId=null;
  const db=await shelf;
  if(!db){$('fileMessage').textContent='Local storage unavailable. Save a .sand file before leaving your work.';return}
  try {
    const items=await readStore(db,'recent');
    items.sort((a,b)=>b.time-a.time);
    const tiles=items.map(item=>workTile(item,()=>readStore(db,'work',item.id)));
    if(!items.some(item=>item.id==='legacy-last')){
      const oldTile=await previousCanvas();
      if(oldTile)tiles.push(oldTile);
    }
    $('savedGroup').hidden=!tiles.length;
    $('saves').replaceChildren(...tiles);
  } catch { $('fileMessage').textContent='Recent files could not be loaded.' }
}
async function saveBeforeLeaving(){
  if(!docId)return true;
  if(dirty){changes++;dirty=false}
  if(await keepWork())return true;
  return confirm('This canvas could not be saved locally. Leave without saving? Choose Cancel to save a .sand file first.');
}
function resetControls(){
  keys.clear();padDown=hard=lampDown=overTray=false;
  pointer=null;holding();tray.style.transform='';
  dot.style.left=dot.style.top='50%';
  history.length=spare.length=0;
  lampAt={x:-1.22,y:-1.22};
  Object.assign(S,initialState);
  for(const key of ['radius','flow','carve']) $(key).value=S[key];
  palette=initialPalette.slice();
  for(const side of document.querySelectorAll('.side')) side.scrollTop=0;
}
function enterWork(id){
  docId=id||crypto.getRandomValues(new Uint32Array(4)).join('-'); kept=-1;
  visiblePage('work');
  setTool('pour');fitTray();markSlip();resize();
  $('save').dataset.name='export PNG · '+page.width+' × '+page.height;
  $('toFiles').title=page.title+' · Back to Files';
  draw(false);changes++;dirty=false;
  lastTouch=performance.now();
  canvas.focus({preventScroll:true});
}
async function openDocument(source,title,id) {
  if(loading)return;
  loading=true;
  try {
    const work=await source();
    if(!validWork(work)) throw Error('Invalid file');
    if(!await saveBeforeLeaving())return;
    resetControls();
    page=describe(work,title);
    if(!unpackWork(work)) throw Error('Invalid file');
    enterWork(id);
  } catch(e){ message('Could not open this work. Choose a valid .sand file.');console.warn(e) }
  finally{loading=false}
}
async function exampleWork(item){
  const packed=Uint8Array.from(atob(item.packed),c=>c.charCodeAt(0));
  const stream=new Blob([packed]).stream().pipeThrough(new DecompressionStream('gzip'));
  return fileToWork(await new Response(stream).blob());
}
$('examples').replaceChildren(...examples.map(item=>workTile(item,()=>exampleWork(item),false)));
$('toFiles').onclick=async()=>{
  if(loading)return;
  loading=true;
  try { if(await saveBeforeLeaving()) await showFiles() } finally {loading=false}
};
$('diskOpen').onclick=$('openProject').onclick=()=>$('projectFile').click();
$('projectFile').onchange=e=>{
  const file=e.target.files[0]; e.target.value='';
  if(file)openDocument(()=>fileToWork(file),file.name.replace(/\.sand$/i,''));
};
$('saveProject').onclick=()=>giveFile(workToFile(),fileName()+'.sand','Sand & Glue work','.sand','application/octet-stream');
$('save').onclick=async()=>{
  const filename=fileName()+'.png';
  let result;
  try{
    canvas.width=page.width;canvas.height=page.height;
    if(gl.drawingBufferWidth!==page.width||gl.drawingBufferHeight!==page.height) throw Error('Output size not supported');
    draw(false);
    result=new Promise(resolve=>canvas.toBlob(resolve,'image/png'));
  }catch{message('PNG export failed. Try a smaller canvas.')}
  finally{resize();draw(S.showGlue||S.tool==='glue'||S.tool==='unglue')}
  if(result){
    const png=await result;
    if(!png)message('PNG export failed.');
    else await giveFile(png,filename,'Picture','.png','image/png');
  }
};
const docW=$('docW'),docH=$('docH');
function shapeFor(w,h){
  return Object.keys(formats).find(k=>w*formats[k][1]===h*formats[k][0])||'custom';
}
function newPreview(){
  if(setup.hidden)return;
  const w=docW.valueAsNumber,h=docH.valueAsNumber,shape=shapeFor(w,h);
  const valid=validDimensions(w,h);
  $('create').disabled=!valid;
  $('formIssue').textContent=valid?'':'Use 256–4096 px and a ratio from 1:4 to 4:1.';
  for(const b of $('formats').children)b.setAttribute('aria-pressed',shape===b.dataset.format);
  for(const b of $('grains').children)b.setAttribute('aria-pressed',grain===b.dataset.grain);
  for(const b of $('groundsNew').children)b.setAttribute('aria-pressed',ground===b.dataset.tone);
  if(!valid)return;
  const scale=Math.min(($('paperPreview').clientWidth-100)/w,($('paperPreview').clientHeight-100)/h);
  Object.assign($('sheet').style,{width:w*scale+'px',height:h*scale+'px',background:ground});
  $('sheetLabel').textContent=w+' × '+h+' px';
}
$('goBack').onclick=()=>visiblePage('files');
$('newFile').onclick=()=>{
  if(loading)return;
  visiblePage('new');
  $('titleInput').value='Untitled';
  grain='medium';ground=GROUNDS[0];
  docW.value=docH.value=2048;
  newPreview();$('titleInput').select();
};
for(const b of $('formats').children)b.onclick=()=>{
  [docW.value,docH.value]=formats[b.dataset.format];newPreview();
};
for(const b of $('grains').children)b.onclick=()=>{grain=b.dataset.grain;newPreview()};
for(const color of GROUNDS){
  const b=document.createElement('button'); b.type='button'; b.dataset.tone=color;
  b.style.background=color;b.setAttribute('aria-label','Background '+color);
  b.onclick=()=>{ground=color;newPreview()};
  $('groundsNew').append(b);
}
const ownGround=document.createElement('label');
ownGround.innerHTML='+<input aria-label="Custom background" type="color" value="#9c6767">';
ownGround.querySelector('input').oninput=e=>{
  ownGround.style.background=ground=ownGround.dataset.tone=e.target.value;newPreview();
};
$('groundsNew').append(ownGround);
docW.oninput=docH.oninput=newPreview;
addEventListener('resize',newPreview);
$('newDoc').onsubmit=e=>{
  e.preventDefault();
  const width=docW.valueAsNumber,height=docH.valueAsNumber;
  if(!validDimensions(width,height)||loading)return;
  resetControls();
  page={title:$('titleInput').value.trim()||'Untitled',width,height};
  S.shape=shapeFor(width,height);S.size=grain;S.bg=ground;
  makeTray(...cellsFor(S.shape,grain));
  buildLut();renderSwatches();enterWork();
};
addEventListener('keydown',e=>{
  if(!working) {
    if(e.key==='Escape'&&!setup.hidden)visiblePage('files');
    e.stopImmediatePropagation();
  }
},true);
addEventListener('blur',()=>{
  if(pointer)lift();
  keys.clear();hard=false;padUp();lampDown=false;
});
for (const ev of ['pointerdown','pointermove','keydown','wheel']) addEventListener(ev,()=>lastTouch=performance.now(),true);
setInterval(async()=>{
  if(working&&!loading&&!pointer&&!S.tiltX&&!S.tiltY&&performance.now()-lastTouch>1500&&kept!==changes){
    lastTouch=performance.now();
    if(!await keepWork()) {message('Local save unavailable. Use Save for a .sand copy.');lastTouch+=30000}
  }
},1000);
addEventListener('pagehide',()=>{if(working){changes++;keepWork()}});
showFiles();

// ---------------------------------------------------------------- loop
let settled=false;
function frame() {
  if(!working){requestAnimationFrame(frame);return}
  if(!settled||dirty||pointer||S.targetX||S.targetY||S.tiltX||S.tiltY){
    if(dirty)resize();
    tick();
    settled=!pointer&&!S.tiltX&&!S.tiltY&&!active.includes(1);
  }
  if (dirty) { changes++; draw(S.showGlue || S.tool === 'glue' || S.tool === 'unglue'); dirty = false; }
  requestAnimationFrame(frame);
}
function tick() {
  // the tray eases toward where the hand holds it, and back to flat when let go
  const ox = S.tiltX, oy = S.tiltY;
  S.tiltX += (S.targetX - S.tiltX) * 0.15; S.tiltY += (S.targetY - S.tiltY) * 0.15;
  if (Math.abs(S.tiltX) < 0.01 && !S.targetX) S.tiltX = 0;
  if (Math.abs(S.tiltY) < 0.01 && !S.targetY) S.tiltY = 0;
  stirred = ox !== S.tiltX || oy !== S.tiltY;
  if (stirred) {
    active.fill(1);
    showTilt();
  }
  if(pointer)applySamples(performance.now());
  // steeper than TILT_HOLD = more steps per frame = faster sand. Up to the gentle range this is 3 to 9 steps.
  const over = Math.max(0, (Math.hypot(S.tiltX, S.tiltY) - TILT_HOLD) / (PRESET_TILT - TILT_HOLD));
  const steps = 3 + Math.round(over * 6), want = Math.min(9, steps);
  // The sand gets SAND_MS of each frame and no more, so the tools always answer at once. When one step is so
  // heavy (a full tray, all of it sliding) that the wanted steps do not fit, fewer steps are taken and every
  // grain is made more ready to move in each of them: the sand loses some speed, the hand loses none.
  const fit = Math.max(1, Math.min(want, Math.floor(SAND_MS / stepCost)));
  const t0 = performance.now();
  for (let n = 0; n < fit; n++) step(want / fit);
  stepCost = Math.max(0.05, stepCost * 0.6 + (performance.now() - t0) / fit * 0.4);
  if (steps > 9) fling(Math.min(60, steps - 9));
}
const SAND_MS = 7;        // how much of a frame (16.7 ms at 60 frames a second) the sand may use
let stepCost = 1;         // how long one step has been taking lately, in ms
// for testing in the console
window.sand = { S, H, step, fling, tick, addGrain, applyTool, draw, snapshot, undo, changeTray, packWork, unpackWork, workToFile, fileToWork,
  get NX() { return NX; }, get NY() { return NY; }, get h() { return h; }, get glue() { return glue; }, get stack() { return stack; } };
fitTray(); markSlip();
requestAnimationFrame(frame);
