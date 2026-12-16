/* Boom Therapy: Smash the World. Plain canvas, no dependencies. */
(() => {
'use strict';
const $ = id => document.getElementById(id);
const cv = $('game'), ctx = cv.getContext('2d', { alpha: false });
const TAU = Math.PI * 2, clamp = (v, a, b) => v < a ? a : v > b ? b : v, lerp = (a, b, t) => a + (b - a) * t;
const rnd = (a = 1, b) => b === undefined ? Math.random() * a : a + Math.random() * (b - a);
const rint = (a, b) => a + Math.floor(Math.random() * (b - a + 1));
const pick = a => a[Math.floor(Math.random() * a.length)];
const fmt = n => { n = Math.floor(n); if (n < 1000) return '' + n; const u = ['K', 'M', 'B', 'T', 'Q']; let k = -1; while (n >= 1000 && k < 4) { n /= 1000; k++; } return (n < 10 ? n.toFixed(2) : n < 100 ? n.toFixed(1) : n.toFixed(0)) + u[k]; };
const mmss = s => Math.floor(s / 60) + ':' + String(Math.floor(s % 60)).padStart(2, '0');
const BOT = location.hash.includes('bot'), BOTN = +(location.hash.match(/bot(\d+)/) || [0, 8])[1], TEST = location.hash.includes('test');
const COARSE = window.matchMedia && matchMedia('(pointer:coarse)').matches;
const CELLS = COARSE ? 22000 : 30000, MAXP = COARSE ? 900 : 1700, GRAV = 95;

/* ======================= save ======================= */
const KEY = 'boomtherapy.v1';
const S = { cash: 0, earned: 0, own: { blaster: 1 }, cur: 'blaster', scene: 0, open: [1, 0, 0, 0, 0, 0], lvl: [0, 0, 0, 0, 0, 0], best: [0, 0, 0, 0, 0, 0],
  up: { power: 0, blast: 0, cash: 0, rage: 0 }, word: 'MONDAY', muted: false, wipes: 0, nukes: 0 };
function loadSave() {
  try {
    const o = JSON.parse(localStorage.getItem(KEY)); if (!o || typeof o !== 'object') return;
    for (const k in S) if (k in o && typeof o[k] === typeof S[k]) { if (Array.isArray(S[k])) { if (Array.isArray(o[k])) o[k].forEach((v, i) => { if (i < S[k].length && typeof v === 'number') S[k][i] = v; }); } else if (typeof S[k] === 'object') Object.assign(S[k], o[k]); else S[k] = o[k]; }
  } catch (e) { /* no save yet */ }
  S.open[0] = 1; S.own.blaster = 1; if (!isFinite(S.cash)) S.cash = 0;
}
function persist() { try { localStorage.setItem(KEY, JSON.stringify(S)); } catch (e) { /* storage is full or blocked */ } }

/* ======================= materials ======================= */
const rgb = (r, g, b) => (255 << 24 | (b & 255) << 16 | (g & 255) << 8 | (r & 255)) >>> 0;
const mul = (c, f) => rgb(Math.min(255, (c & 255) * f) | 0, Math.min(255, (c >> 8 & 255) * f) | 0, Math.min(255, (c >> 16 & 255) * f) | 0);
const dark = c => rgb(Math.max(22, (c & 255) * 0.84) | 0, Math.max(20, (c >> 8 & 255) * 0.82) | 0, Math.max(22, (c >> 16 & 255) * 0.82) | 0);
const cssCache = new Map();
const css = c => { let s = cssCache.get(c); if (!s) { if (cssCache.size > 6000) cssCache.clear(); s = 'rgb(' + (c & 255) + ',' + (c >> 8 & 255) + ',' + (c >> 16 & 255) + ')'; cssCache.set(c, s); } return s; };
const AIR = 0, BED = 1, DIRT = 2, GLASS = 3, WOOD = 4, BRICK = 5, CONC = 6, STEEL = 7, PAINT = 8, TNT = 9, GOLD = 10, LEAF = 11, LIGHT = 12, FUEL = 13, ROCK = 14, MAGMA = 15, CORE = 16, GAS = 17;
//            hp   val flam  ex  snd (0 stone, 1 wood, 2 metal, 3 glass)
const MAT = [[0, 0, 0, 0, 0], [1e9, 0, 0, 0, 0], [5, 0, 0, 0, 0], [0.8, 2, 0, 0, 3], [2.4, 1, 1, 0, 1], [3, 2, 0, 0, 0], [5, 3, 0, 0, 0], [8, 5, 0, 0, 2], [2.5, 2, 0, 0, 2],
  [1, 6, 0, 7, 1], [4, 40, 0, 0, 2], [0.8, 1, 1, 0, 1], [0.8, 3, 0, 0, 3], [2, 6, 0, 8.5, 2], [4.5, 2, 0, 0, 0], [3.5, 3, 0, 0, 0], [8, 8, 0, 0, 2], [1.5, 4, 0, 4.5, 2]]
  .map(a => ({ hp: a[0], val: a[1], flam: a[2], ex: a[3], snd: a[4] }));

/* ======================= state ======================= */
let cw = 1, ch = 1, dpr = 1, playH = 1, cs = 4, ox = 0, oy = 0;
let GW = 0, GH = 0, N = 0, gy = 0, mat, hp, px, vis, stack, comp, burn, bl, nb = 0, img, pxDirty = true, dirty = false;
const gcv = document.createElement('canvas'), gctx = gcv.getContext('2d');
const bgcv = document.createElement('canvas'), bgx = bgcv.getContext('2d'), BGS = 3;
const G = { glints: [], drops: [], grav: 95, twist: null, mood: null, trial: null, state: 'title', total: 1, left: 1, value: 0, time: 0, sceneCash: 0, mult: 1, pow: 1, rad: 1, rg: 2.4, hpMul: 1, space: false, anchors: [], cx: 0, cy: 0,
  rage: 0, idle: 0, pend: 0, pn: 0, pxs: 0, pys: 0, pendT: 0, burst: 0, burstAcc: 0, burstT: 0, snd: [0, 0, 0, 0], pr: 0.5, shake: 0, flash: 0, slow: 0, kick: 0,
  banner: null, wt: 0, uiT: 0, saveT: 0, settleT: 0, fireT: 0, hintT: 0, simT: 0, log: [], bonus: 0, doubled: false, sky: ['#000', '#000'], floor: '#000', clouds: [], smokers: [], stars: false };
const aim = { x: 0, y: 0, lx: 0, ly: 0, down: false, seen: false, id: -1 };
let parts = [], fx = [], floats = [], chunks = [], shots = [], booms = [], holes = [], SUCK = null, nk = null;

/* ======================= audio ======================= */
const AU = { ctx: null, out: null, sfx: null, mus: null, noiseBuf: null, next: 0, step: 0, flame: null, laser: null, lim: {} };
const CG = { sdk: null, on: false, playing: false, ad: false, mute: false, busy: false, noAds: false };
const outVol = () => S.muted || CG.mute || CG.ad ? 0 : 0.9;
function syncVol() { if (AU.ctx) AU.out.gain.setTargetAtTime(outVol(), AU.ctx.currentTime, 0.03); }
function audioInit() {
  if (BOT) return;
  if (AU.ctx) { if (AU.ctx.state !== 'running') AU.ctx.resume().catch(() => {}); return; }
  try {
    const AC = window.AudioContext || window.webkitAudioContext; if (!AC) return;
    const c = AU.ctx = new AC(), comp = c.createDynamicsCompressor(); comp.threshold.value = -16; comp.ratio.value = 6;
    AU.out = c.createGain(); AU.out.gain.value = outVol(); AU.sfx = c.createGain(); AU.sfx.gain.value = 0.8; AU.mus = c.createGain(); AU.mus.gain.value = 0.2;
    AU.sfx.connect(comp); AU.mus.connect(comp); comp.connect(AU.out); AU.out.connect(c.destination);
    const b = c.createBuffer(1, c.sampleRate, c.sampleRate), d = b.getChannelData(0); for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
    AU.noiseBuf = b; AU.next = c.currentTime + 0.1;
    // two sustained voices: the flamethrower hiss and the death ray hum
    const fs = c.createBufferSource(), ff = c.createBiquadFilter(); fs.buffer = b; fs.loop = true; ff.type = 'bandpass'; ff.frequency.value = 900; ff.Q.value = 0.6; AU.flame = c.createGain(); AU.flame.gain.value = 0; fs.connect(ff); ff.connect(AU.flame); AU.flame.connect(AU.sfx); fs.start();
    const lo = c.createOscillator(), lo2 = c.createOscillator(); lo.type = 'sawtooth'; lo.frequency.value = 96; lo2.type = 'square'; lo2.frequency.value = 1450; AU.laser = c.createGain(); AU.laser.gain.value = 0; const l2 = c.createGain(); l2.gain.value = 0.12; lo.connect(AU.laser); lo2.connect(l2); l2.connect(AU.laser); AU.laser.connect(AU.sfx); lo.start(); lo2.start();
    if (c.state === 'suspended') c.resume().catch(() => {});
  } catch (e) { AU.ctx = null; }
}
function tone(f, dur, vol, type = 'triangle', delay = 0, slide = 0, dest) {
  const c = AU.ctx; if (!c) return; const t = c.currentTime + Math.max(0, delay), o = c.createOscillator(), g = c.createGain();
  o.type = type; o.frequency.setValueAtTime(f, t); if (slide) o.frequency.exponentialRampToValueAtTime(Math.max(20, slide), t + dur);
  g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(vol, t + 0.008); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
  o.connect(g); g.connect(dest || AU.sfx); o.start(t); o.stop(t + dur + 0.03);
}
function noise(dur, vol, f0, f1 = 0, q = 1, type = 'bandpass', delay = 0, dest) {
  const c = AU.ctx; if (!c) return; const t = c.currentTime + delay, s = c.createBufferSource(), f = c.createBiquadFilter(), g = c.createGain();
  s.buffer = AU.noiseBuf; s.loop = true; f.type = type; f.Q.value = q; f.frequency.setValueAtTime(f0, t); if (f1) f.frequency.exponentialRampToValueAtTime(Math.max(30, f1), t + dur);
  g.gain.setValueAtTime(vol, t); g.gain.exponentialRampToValueAtTime(0.0001, t + dur); s.connect(f); f.connect(g); g.connect(dest || AU.sfx); s.start(t, Math.random() * 0.5); s.stop(t + dur + 0.03);
}
const SND = {
  shot() { noise(0.06, 0.22, 2400, 600, 1.2); tone(520, 0.05, 0.08, 'square', 0, 180); },
  shotgun() { noise(0.18, 0.5, 1500, 200, 0.8, 'lowpass'); tone(120, 0.12, 0.3, 'sine', 0, 50); },
  mini() { noise(0.04, 0.17, 3000, 900, 1.5); },
  whoosh() { noise(0.3, 0.2, 400, 2400, 2); },
  beep() { tone(1200, 0.05, 0.1, 'square'); },
  boom(r) { const v = clamp(r / 14, 0.25, 1); noise(0.35 + v * 0.5, 0.5 * v + 0.2, 900, 40, 0.7, 'lowpass'); tone(110 - v * 40, 0.3 + v * 0.4, 0.5 * v + 0.15, 'sine', 0, 28); },
  thunder() { noise(0.08, 0.6, 6000, 1500, 0.5, 'highpass'); noise(1.1, 0.5, 500, 40, 0.6, 'lowpass'); },
  nuke() { noise(2.6, 0.9, 700, 25, 0.5, 'lowpass'); tone(70, 2.2, 0.8, 'sine', 0, 22); tone(45, 2.6, 0.6, 'triangle', 0, 20); },
  fall() { tone(1500, 0.6, 0.12, 'sine', 0, 220); },
  crumble(n) { const v = clamp(Math.log2(n + 1) / 9, 0.05, 0.7); noise(0.12 + v * 0.25, v * 0.5, 500 + rnd(300), 90, 0.7, 'lowpass'); },
  glass() { tone(2200 + rnd(1800), 0.09, 0.05, 'triangle'); tone(3100 + rnd(2000), 0.12, 0.04, 'sine', 0.02); },
  metal() { tone(300 + rnd(200), 0.12, 0.05, 'square', 0, 150); },
  thud(v) { tone(70, 0.18, clamp(v, 0.1, 0.6), 'sine', 0, 35); noise(0.15, v * 0.4, 300, 60, 0.8, 'lowpass'); },
  hole() { tone(60, 3.2, 0.4, 'sawtooth', 0, 30); noise(3.2, 0.15, 200, 2000, 3); },
  rumble() { noise(1.4, 0.18, 260, 40, 0.6, 'lowpass', 0.15); },
  buy() { tone(660, 0.07, 0.14, 'square'); tone(990, 0.12, 0.14, 'square', 0.06); },
  nope() { tone(160, 0.1, 0.16, 'square', 0, 110); },
  click() { tone(880, 0.04, 0.08, 'square'); },
  unlock() { [0, 4, 7, 12, 16].forEach((s, k) => tone(440 * Math.pow(2, s / 12), 0.2, 0.14, 'square', k * 0.07)); },
  wipe() { [0, 5, 7, 12, 17, 19, 24].forEach((s, k) => tone(330 * Math.pow(2, s / 12), 0.3, 0.14, 'square', k * 0.09)); },
  ready() { tone(520, 0.12, 0.16, 'square'); tone(780, 0.2, 0.16, 'square', 0.13); }
};
const LIMIT = { crumble: 60, glass: 45, metal: 80, boom: 35, thud: 60, shot: 0, mini: 30 };
for (const k in SND) { const f = SND[k], gap = LIMIT[k] || 0; SND[k] = (...a) => { if (!AU.ctx || BOT) return; if (gap) { const t = performance.now(); if (t - (AU.lim[k] || 0) < gap) return; AU.lim[k] = t; } f(...a); }; }
const STEP = 60 / 116 / 4, RIFF = [0, 0, 12, 0, 3, 0, 10, 12, 0, 0, 12, 0, 5, 3, 0, 7];
function musicTick() {
  const c = AU.ctx; if (!c || c.state !== 'running') return;
  if (AU.next < c.currentTime - 0.2) AU.next = c.currentTime + 0.05;
  const on = G.state === 'play' || G.state === 'wipe', heat = on ? G.rage : 0;
  while (AU.next < c.currentTime + 0.12) {
    const s = AU.step % 16, d = AU.next - c.currentTime, root = [40, 40, 43, 38][(AU.step >> 4) % 4], hz = m => 440 * Math.pow(2, (m - 69) / 12);
    if (s % 4 === 0) { tone(on ? 130 : 90, 0.16, on ? 0.9 : 0.4, 'sine', d, 38, AU.mus); }
    if (on && s % 2 === 0) tone(hz(root + RIFF[s]), STEP * 1.6, 0.4, 'sawtooth', d, 0, AU.mus);
    if (on && heat > 0.25 && s % 4 === 2) noise(0.04, 0.25, 7000, 0, 1, 'highpass', d, AU.mus);
    if (on && heat > 0.6 && (s === 3 || s === 11 || s === 14)) tone(hz(root + 24 + RIFF[(s * 5) % 16]), STEP * 1.2, 0.14, 'square', d, 0, AU.mus);
    if (on && s === 12) noise(0.09, 0.3, 1800, 500, 1, 'bandpass', d, AU.mus);
    AU.next += STEP; AU.step++;
  }
}
function setMuted(m) {
  S.muted = m; persist(); syncVol();
  const b = $('btnMute'); b.setAttribute('aria-pressed', String(m)); b.setAttribute('aria-label', m ? 'Unmute sound' : 'Mute sound');
  $('mWave').style.display = m ? 'none' : ''; $('mX').style.display = m ? '' : 'none';
}

/* ======================= portal hooks (none in this build) ======================= */
function cgTry(fn) { if (CG.on) { try { fn(CG.sdk); } catch (e) { /* the SDK refused the call: keep playing */ } } }
function cgGameplay(on) { if (CG.on && CG.playing !== on) { CG.playing = on; cgTry(s => on ? s.game.gameplayStart() : s.game.gameplayStop()); } }
const adsOn = () => CG.on && !CG.noAds;
function cgBreak(next) {                       // ad break between two targets; the next target always starts
  if (CG.busy) return;
  if (!adsOn()) { next(); return; }
  CG.busy = true; let done = false;
  const go = () => { if (done) return; done = true; clearTimeout(guard); CG.busy = false; next(); };
  const end = e => { CG.ad = false; syncVol(); if (e && e.code === 'adsDisabled') CG.noAds = true; go(); };
  const guard = setTimeout(go, 4000);
  try { CG.sdk.ad.requestAd('midgame', { adStarted: () => { clearTimeout(guard); CG.ad = true; syncVol(); }, adFinished: () => end(), adError: end }); } catch (e) { end(); }
}
function cgReward(ok) {                        // optional rewarded ad; the reward is given only if the ad really played
  if (CG.busy || !adsOn()) return;
  CG.busy = true; let done = false;
  const fin = good => { if (done) return; done = true; clearTimeout(guard); CG.busy = false; CG.ad = false; syncVol(); if (good) ok(); else { toast('No ad available right now'); refreshPanel(); } };
  const guard = setTimeout(() => fin(false), 6000);
  try {
    CG.sdk.ad.requestAd('rewarded', { adStarted: () => { clearTimeout(guard); CG.ad = true; syncVol(); }, adFinished: () => fin(true),
      adError: e => { if (e && e.code === 'adsDisabled') CG.noAds = true; fin(false); } });
  } catch (e) { fin(false); }
}
function cgLoad() {}

/* ======================= layout and grid ======================= */
function resize() {
  dpr = Math.min(window.devicePixelRatio || 1, 2); cw = Math.max(200, innerWidth); ch = Math.max(200, innerHeight);
  cv.width = Math.round(cw * dpr); cv.height = Math.round(ch * dpr);
  playH = Math.max(120, ch - $('bar').offsetHeight); fit(); vig = null;
}
function fit() { if (!GW) return; cs = Math.min(cw / GW, playH / GH); ox = (cw - GW * cs) / 2; oy = playH - GH * cs; }
function sizeGrid() {
  const asp = clamp(cw / playH, 0.5, 2.3);
  GW = Math.round(Math.sqrt(CELLS * asp)); GH = Math.round(GW / asp); N = GW * GH;
  mat = new Uint8Array(N); hp = new Float32Array(N); vis = new Uint8Array(N); stack = new Int32Array(N); comp = new Int32Array(N); burn = new Uint8Array(N); bl = new Int32Array(4000); nb = 0;
  gcv.width = GW; gcv.height = GH; img = gctx.createImageData(GW, GH); px = new Uint32Array(img.data.buffer);
  bgcv.width = GW * BGS; bgcv.height = GH * BGS; bgx.setTransform(BGS, 0, 0, BGS, 0, 0);
  fit();
}

/* ======================= particles and effects ======================= */
// particle kinds: 0 debris, 1 spark, 2 smoke, 3 fire, 5 pulled into a black hole
function P(t, x, y, vx, vy, life, s, c) { if (parts.length < MAXP + (t ? 300 : 0)) parts.push({ t, x, y, vx, vy, life, max: life, s, c }); }
function sparks(x, y, n, c = '#ffe9a0', sp = 40) { for (let k = 0; k < n; k++) { const a = rnd(TAU), v = rnd(sp * 0.3, sp); P(1, x, y, Math.cos(a) * v, Math.sin(a) * v - 10, rnd(0.15, 0.4), rnd(0.5, 0.9), c); } }
function smoke(x, y, n, c = '#3a3a40', s = 3) { for (let k = 0; k < n; k++) P(2, x + rnd(-2, 2), y + rnd(-2, 2), rnd(-6, 6), rnd(-16, -4), rnd(0.8, 2), rnd(s * 0.6, s * 1.4), c); }
function fireball(x, y, r) { for (let k = 0; k < r * 3.4; k++) { const a = rnd(TAU), d = rnd(r * 0.75), v = rnd(4, 16 + r); P(3, x + Math.cos(a) * d, y + Math.sin(a) * d, Math.cos(a) * v, Math.sin(a) * v - rnd(4, 18), rnd(0.3, 0.9), rnd(1.6, 2.6 + r * 0.28), pick(['#ffd34d', '#ff9b2f', '#ff5a1f', '#fff1a8'])); } }
const shake = v => { G.shake = Math.min(2.2, Math.max(G.shake, v)); };
const flash = v => { G.flash = Math.max(G.flash, v); };
function float(x, y, text, c = '#7dffa0', s = 1) { floats.push({ x, y, text, c, s, life: 1, max: 1 }); if (floats.length > 28) floats.shift(); }
function banner(text, c = '#ffd400', dur = 1.4, sub = '') { G.banner = { text, c, t: 0, dur, sub }; }
let toastT = 0;
function toast(msg) { const t = $('toast'); t.textContent = msg; t.hidden = false; clearTimeout(toastT); toastT = setTimeout(() => { t.hidden = true; }, 2200); }

/* ======================= destruction ======================= */
function reward(m, c, x, y, bx, by, f, quiet) {
  const p = MAT[m];
  if (p.val) {
    G.left--; const a = p.val * G.mult * (1 + G.rage); S.cash += a; S.earned += a; G.sceneCash += a; G.pend += a; G.pn++; G.pxs += x; G.pys += y;
    if (!quiet) { G.rage = Math.min(1, G.rage + G.rg / G.total); G.idle = 0; }
  }
  G.burst++; G.snd[p.snd]++;
  if (p.ex && G.state !== 'wipe') boomAt(x, y, p.ex);
  if (parts.length < MAXP && Math.random() < G.pr) {
    if (SUCK) parts.push({ t: 5, x: x + 0.5, y: y + 0.5, vx: rnd(-6, 6), vy: rnd(-6, 6), life: 1.6, max: 1.6, s: 0.9, c, h: SUCK });
    else {
      const dx = x - bx, dy = y - by, d = Math.hypot(dx, dy) || 1, sp = (f * 4 + 10) * (0.35 + Math.random());
      parts.push({ t: 0, x: x + 0.5, y: y + 0.5, vx: dx / d * sp + rnd(-9, 9), vy: dy / d * sp - rnd(3, 24), life: rnd(0.7, 1.9), max: 1.9, s: m === GLASS ? 0.6 : rnd(0.7, 1), c: m === GLASS ? 0xfffff0d8 : c });
    }
  }
}
function kill(i, x, y, bx, by, f, quiet) {
  const m = mat[i], c = px[i];
  mat[i] = 0; px[i] = 0; burn[i] = 0; pxDirty = true; dirty = true;
  reward(m, c, x, y, bx, by, f, quiet);
}
function boomAt(x, y, r) { const q = r * 0.6; for (const b of booms) if (Math.abs(b.x - x) < q && Math.abs(b.y - y) < q) return; booms.push({ x, y, r, t: rnd(0.05, 0.22) }); }
function ignite(i) { if (!burn[i] && nb < bl.length) { burn[i] = 1; bl[nb++] = i; } }
function blast(cx, cy, r, dmg, fire, quiet) {
  r *= G.rad; dmg *= G.pow;
  const x0 = Math.max(0, Math.floor(cx - r)), x1 = Math.min(GW - 1, Math.ceil(cx + r)), y0 = Math.max(0, Math.floor(cy - r)), y1 = Math.min(GH - 1, Math.ceil(cy + r)), r2 = r * r;
  for (let y = y0; y <= y1; y++) {
    const dy = y - cy;
    for (let x = x0; x <= x1; x++) {
      const dx = x - cx, d2 = dx * dx + dy * dy; if (d2 > r2) continue;
      const i = y * GW + x, m = mat[i]; if (m < 2) continue;
      const d = dmg * (1 - 0.65 * Math.sqrt(d2) / r) * (0.7 + Math.random() * 0.6);
      if (hp[i] <= d) kill(i, x, y, cx, cy, r, quiet);
      else { hp[i] -= d; if (d > 1 || Math.random() < d) { px[i] = dark(px[i]); pxDirty = true; } if (fire && MAT[m].flam && Math.random() < 0.6) ignite(i); }
    }
  }
  for (const c of chunks) if (cx > c.x - r && cx < c.x + c.w + r && cy > c.y - r && cy < c.y + c.h + r) hitChunk(c, cx, cy, r, dmg, quiet);
  if (r > 4) for (const p of parts) { if (p.t !== 0) continue; const dx = p.x - cx, dy = p.y - cy, d2 = dx * dx + dy * dy; if (d2 < r2 * 2.5 && d2 > 0.01) { const d = Math.sqrt(d2), k = r * 6 / (d + 3); p.vx += dx / d * k; p.vy += dy / d * k - 4; } }
}
function explode(x, y, r, dmg, fire = true, quiet = false) {
  blast(x, y, r, dmg, fire, quiet);
  const R = r * G.rad;
  fx.push({ k: 2, x, y, r: R * 2, life: 0.44, max: 0.44, c: '255,170,70' }, { k: 0, x, y, r: R * 1.8, life: 0.36, max: 0.36 });
  fireball(x, y, R); smoke(x, y, Math.min(14, R), '#2b2b31', 2 + R * 0.18); sparks(x, y, Math.min(20, R * 1.5), '#ffd27a', 30 + R * 4);
  shake(Math.min(1.6, R / 12)); SND.boom(R);
}

/* loose pieces: anything no longer connected to the ground (or, in space, to the planet core) breaks off and falls */
function settle() {
  dirty = false; vis.fill(0); let sp = 0;
  if (G.space) { for (const i of G.anchors) if (mat[i] && !vis[i]) { vis[i] = 1; stack[sp++] = i; } }
  else { const b = (GH - 1) * GW; for (let x = 0; x < GW; x++) if (mat[b + x]) { vis[b + x] = 1; stack[sp++] = b + x; } }
  while (sp) {
    const i = stack[--sp], x = i % GW;
    if (x > 0 && mat[i - 1] && !vis[i - 1]) { vis[i - 1] = 1; stack[sp++] = i - 1; }
    if (x < GW - 1 && mat[i + 1] && !vis[i + 1]) { vis[i + 1] = 1; stack[sp++] = i + 1; }
    if (i >= GW && mat[i - GW] && !vis[i - GW]) { vis[i - GW] = 1; stack[sp++] = i - GW; }
    if (i < N - GW && mat[i + GW] && !vis[i + GW]) { vis[i + GW] = 1; stack[sp++] = i + GW; }
  }
  for (let s = 0; s < N; s++) {
    if (!mat[s] || vis[s]) continue;
    let n = 0; sp = 0; stack[sp++] = s; vis[s] = 1;
    while (sp) {
      const i = stack[--sp], x = i % GW; comp[n++] = i;
      if (x > 0 && mat[i - 1] && !vis[i - 1]) { vis[i - 1] = 1; stack[sp++] = i - 1; }
      if (x < GW - 1 && mat[i + 1] && !vis[i + 1]) { vis[i + 1] = 1; stack[sp++] = i + 1; }
      if (i >= GW && mat[i - GW] && !vis[i - GW]) { vis[i - GW] = 1; stack[sp++] = i - GW; }
      if (i < N - GW && mat[i + GW] && !vis[i + GW]) { vis[i + GW] = 1; stack[sp++] = i + GW; }
    }
    if (n <= 4) { for (let k = 0; k < n; k++) { const i = comp[k], x = i % GW, y = (i / GW) | 0; kill(i, x, y, x, y + 2, 2); } }
    else makeChunk(n);
  }
}
function makeChunk(n) {
  let x0 = GW, x1 = 0, y0 = GH, y1 = 0;
  for (let k = 0; k < n; k++) { const i = comp[k], x = i % GW, y = (i / GW) | 0; if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y; }
  const w = x1 - x0 + 1, h = y1 - y0 + 1, occ = new Int32Array(w * h).fill(-1);
  const c = { x: x0, y: y0, w, h, fx: 0, fy: 0, vx: 0, vy: 0, n, alive: n, lx: new Int16Array(n), ly: new Int16Array(n), m: new Uint8Array(n), hp: new Float32Array(n), c: new Uint32Array(n), below: new Uint8Array(n), load: new Uint16Array(n), bot: [], cv: null, cx: null };
  for (let k = 0; k < n; k++) {
    const i = comp[k], lx = i % GW - x0, ly = ((i / GW) | 0) - y0;
    c.lx[k] = lx; c.ly[k] = ly; c.m[k] = mat[i]; c.hp[k] = hp[i]; c.c[k] = px[i]; occ[ly * w + lx] = k; mat[i] = 0; px[i] = 0; burn[i] = 0;
  }
  for (let x = 0; x < w; x++) {
    let cnt = 0; for (let y = 0; y < h; y++) { const k = occ[y * w + x]; if (k >= 0) c.load[k] = cnt++; }
    let b = 0; for (let y = h - 1; y >= 0; y--) { const k = occ[y * w + x]; if (k >= 0) { c.below[k] = Math.min(255, b++); if (y === h - 1 || occ[(y + 1) * w + x] < 0) c.bot.push(k); } }
  }
  if (n > 24) {
    c.cv = document.createElement('canvas'); c.cv.width = w; c.cv.height = h; c.cx = c.cv.getContext('2d');
    const im = c.cx.createImageData(w, h), d = new Uint32Array(im.data.buffer); for (let k = 0; k < n; k++) d[c.ly[k] * w + c.lx[k]] = c.c[k]; c.cx.putImageData(im, 0, 0);
  }
  if (G.space) { const dx = x0 + w / 2 - G.cx, dy = y0 + h / 2 - G.cy, d = Math.hypot(dx, dy) || 1, s = rnd(5, 13); c.vx = dx / d * s + rnd(-2, 2); c.vy = dy / d * s + rnd(-2, 2); }
  else c.vx = rnd(-1.5, 1.5);
  pxDirty = true; chunks.push(c);
}
function loose(c, k, bx, by, f, quiet) { const X = c.x + c.lx[k], Y = c.y + c.ly[k]; reward(c.m[k], c.c[k], X, Y, bx, by, f, quiet); c.m[k] = 0; c.alive--; if (c.cx) c.cx.clearRect(c.lx[k], c.ly[k], 1, 1); }
function hitChunk(c, cx, cy, r, dmg, quiet) {
  const r2 = r * r;
  for (let k = 0; k < c.n; k++) {
    if (!c.m[k]) continue; const dx = c.x + c.lx[k] - cx, dy = c.y + c.ly[k] - cy, d2 = dx * dx + dy * dy; if (d2 > r2) continue;
    const d = dmg * (1 - 0.65 * Math.sqrt(d2) / r); if (c.hp[k] <= d) loose(c, k, cx, cy, r, quiet); else c.hp[k] -= d;
  }
  const dx = c.x + c.w / 2 - cx, dy = c.y + c.h / 2 - cy, d = Math.hypot(dx, dy) || 1, kf = Math.min(14, r * 60 / (c.alive + 20));
  c.vx += dx / d * kf; c.vy += dy / d * kf * (G.space ? 1 : 0.4) - (G.space ? 0 : kf * 0.5);
}
function land(c) {
  const v = c.vy; let dead = 0, sx = 0, n = 0;
  for (let k = 0; k < c.n; k++) {
    const m = c.m[k]; if (!m) continue;
    const X = c.x + c.lx[k], Y = c.y + c.ly[k];
    let die = X < 0 || X >= GW || Y < 0 || Y >= GH || mat[Y * GW + X] !== 0;
    if (!die && c.below[k] < 2 && (c.load[k] * 0.1 + v * 0.08) * (0.45 + Math.random()) > c.hp[k] / G.hpMul) die = true;
    if (!die && (m === GLASS || m === LIGHT) && v > 10 && Math.random() < 0.75) die = true;
    if (die) { reward(m, c.c[k], X, Y, X + rnd(-2, 2), Y + 3, 2 + v * 0.05, false); dead++; }
    else { const i = Y * GW + X; mat[i] = m; hp[i] = c.hp[k] * 0.85; px[i] = c.c[k]; }
    sx += X; n++;
  }
  for (const k of c.bot) {            // whatever it lands on takes a hit too
    const X = c.x + c.lx[k], Y = c.y + c.ly[k] + 1; if (X < 0 || X >= GW || Y < 0 || Y >= GH) continue;
    const i = Y * GW + X, m = mat[i]; if (m < 2) continue;
    const d = (c.load[k] * 0.07 + v * 0.07) * Math.random() * G.hpMul; if (hp[i] <= d) kill(i, X, Y, X, Y - 2, 2); else hp[i] -= d;
  }
  if (n > 30) { const by = c.y + c.h; for (let k = 0; k < Math.min(10, n / 40 + 2); k++) P(2, c.x + rnd(c.w), by - rnd(2), rnd(-14, 14), rnd(-9, -2), rnd(0.7, 1.6), rnd(2, 4.5), '#8b8578'); shake(Math.min(0.9, n / 2500 + v * 0.004)); SND.thud(Math.min(0.6, n / 1500 + 0.1)); }
  pxDirty = true; dirty = true;
}
function hitsBelow(c) {
  for (const k of c.bot) { if (!c.m[k]) continue; const X = c.x + c.lx[k], Y = c.y + c.ly[k] + 1; if (Y >= GH) return true; if (Y >= 0 && X >= 0 && X < GW && mat[Y * GW + X]) return true; }
  return false;
}
function hitsSide(c, s) {
  for (let k = 0; k < c.n; k++) { if (!c.m[k]) continue; const X = c.x + c.lx[k] + s, Y = c.y + c.ly[k]; if (Y >= 0 && Y < GH && X >= 0 && X < GW && mat[Y * GW + X]) return true; }
  return false;
}
function stepChunk(c, dt) {
  if (c.alive <= 0) return false;
  if (G.space) {
    c.fx += c.vx * dt; c.fy += c.vy * dt;
    const mx = Math.trunc(c.fx), my = Math.trunc(c.fy); c.x += mx; c.fx -= mx; c.y += my; c.fy -= my;
    if (c.x > GW + 2 || c.x + c.w < -2 || c.y > GH + 2 || c.y + c.h < -2) { for (let k = 0; k < c.n; k++) if (c.m[k]) reward(c.m[k], c.c[k], clamp(c.x + c.lx[k], 0, GW - 1), clamp(c.y + c.ly[k], 0, GH - 1), G.cx, G.cy, 1, true); return false; }
    return true;
  }
  c.vy = Math.min(c.vy + G.grav * dt, G.grav * 1.6); c.fy += c.vy * dt;
  while (c.fy >= 1) { c.fy -= 1; if (hitsBelow(c)) { land(c); return false; } c.y++; }
  if (c.vx) { c.vx *= 1 - 1.5 * dt; c.fx += c.vx * dt; while (Math.abs(c.fx) >= 1) { const s = Math.sign(c.fx); c.fx -= s; if (hitsSide(c, s)) { c.vx = 0; c.fx = 0; break; } c.x += s; } }
  return true;
}
function fireTick() {
  for (let k = nb - 1; k >= 0; k--) {
    const i = bl[k], m = mat[i];
    if (!m || !burn[i]) { burn[i] = 0; bl[k] = bl[--nb]; continue; }
    const x = i % GW, y = (i / GW) | 0;
    hp[i] -= MAT[m].hp * G.hpMul * 0.075;
    if (hp[i] <= 0) { kill(i, x, y, x, y + 3, 2); bl[k] = bl[--nb]; continue; }
    if (Math.random() < 0.4) { const j = i + pick([-1, 1, -GW, -GW, GW, -GW - 1, -GW + 1]); if (j >= 0 && j < N) { const mj = mat[j]; if (mj && MAT[mj].flam) ignite(j); else if (mj && MAT[mj].ex && Math.random() < 0.35) kill(j, j % GW, (j / GW) | 0, x, y, 2); } }
    if (Math.random() < 0.1) P(3, x + 0.5, y, rnd(-3, 3), rnd(-22, -8), rnd(0.25, 0.6), rnd(1, 1.8), pick(['#ffd34d', '#ff9b2f', '#ff5a1f']));
    if (Math.random() < 0.012) P(2, x, y - 1, rnd(-3, 3), rnd(-14, -6), rnd(1, 2), rnd(1.5, 3), '#26262b');
  }
}

/* ======================= scene building ======================= */
function put(x, y, m, c) { if (x < 0 || y < 0 || x >= GW || y >= GH) return; const i = y * GW + x; mat[i] = m; hp[i] = MAT[m].hp * G.hpMul; px[i] = c; }
function clr(x, y, w, h) { for (let yy = y; yy < y + h; yy++) for (let xx = x; xx < x + w; xx++) if (xx >= 0 && yy >= 0 && xx < GW && yy < GH) { mat[yy * GW + xx] = 0; px[yy * GW + xx] = 0; } }
const T = {
  flat: () => 0.94 + Math.random() * 0.12,
  noise: () => 0.78 + Math.random() * 0.44,
  brick: (x, y) => (y % 3 === 2 || (x + ((y / 3 | 0) & 1) * 2) % 4 === 3) ? 0.72 : 0.92 + Math.random() * 0.16,
  conc: (x, y) => y % 6 === 0 ? 0.84 : 0.95 + Math.random() * 0.1,
  steel: (x, y) => y & 1 ? 0.88 : 1.06,
  wood: x => x % 3 === 0 ? 0.8 : 0.95 + Math.random() * 0.12
};
function fill(x, y, w, h, m, c, tex = T.flat) { x = Math.round(x); y = Math.round(y); w = Math.round(w); h = Math.round(h); for (let yy = y; yy < y + h; yy++) for (let xx = x; xx < x + w; xx++) put(xx, yy, m, mul(c, tex(xx, yy))); }
function disc(cx, cy, r, m, c, tex = T.flat) { for (let yy = Math.floor(cy - r); yy <= cy + r; yy++) for (let xx = Math.floor(cx - r); xx <= cx + r; xx++) if ((xx - cx) * (xx - cx) + (yy - cy) * (yy - cy) <= r * r) put(xx, yy, m, mul(c, tex(xx, yy))); }
function line(x0, y0, x1, y1, m, c) { const n = Math.max(Math.abs(x1 - x0), Math.abs(y1 - y0)) || 1; for (let k = 0; k <= n; k++) { const x = Math.round(lerp(x0, x1, k / n)), y = Math.round(lerp(y0, y1, k / n)); put(x, y, m, c); put(x + 1, y, m, c); } }
const K = { brick: rgb(178, 80, 62), conc: rgb(152, 154, 162), steel: rgb(98, 112, 134), wood: rgb(152, 106, 62), glass: rgb(110, 190, 230), lit: rgb(255, 214, 110), tnt: rgb(214, 40, 40), gold: rgb(255, 200, 40),
  leaf: rgb(58, 158, 72), light: rgb(255, 242, 176), tyre: rgb(26, 26, 30), white: rgb(232, 232, 226), red: rgb(255, 60, 60) };
const HUES = [rgb(235, 64, 52), rgb(250, 140, 30), rgb(250, 210, 40), rgb(70, 200, 110), rgb(60, 170, 240), rgb(190, 100, 240), rgb(240, 90, 170)];
const CARC = [rgb(220, 60, 50), rgb(50, 120, 220), rgb(240, 200, 40), rgb(236, 236, 236), rgb(40, 170, 110), rgb(150, 80, 200), rgb(255, 130, 40), rgb(64, 64, 76)];
function ground(top, body) { for (let y = gy; y < GH; y++) for (let x = 0; x < GW; x++) { if (y >= GH - 2) put(x, y, BED, mul(rgb(38, 34, 42), T.flat())); else put(x, y, DIRT, mul(y === gy ? top : body, T.flat())); } G.floor = 'rgb(38,34,42)'; }

/* background painting (cell units, drawn once per target) */
const cmix = (a, b, t) => 'rgb(' + Math.round(lerp(a[0], b[0], t)) + ',' + Math.round(lerp(a[1], b[1], t)) + ',' + Math.round(lerp(a[2], b[2], t)) + ')';
function sky(top, bot, bands = 16) { for (let b = 0; b < bands; b++) { bgx.fillStyle = cmix(top, bot, b / (bands - 1)); bgx.fillRect(0, Math.floor(b * GH / bands), GW, Math.ceil(GH / bands) + 1); } G.sky = [cmix(top, bot, 0), cmix(top, bot, 1)]; }
function orb(x, y, r, c) { bgx.fillStyle = c; bgx.beginPath(); bgx.arc(x, y, r, 0, TAU); bgx.fill(); }
function skyline(base, c, hMin, hMax, wMin, wMax, lit) {
  for (let x = -3; x < GW;) {
    const w = rint(wMin, wMax), h = rint(Math.round(hMin), Math.round(hMax)); bgx.fillStyle = c; bgx.fillRect(x, base - h, w, h + 2);
    if (lit) { bgx.fillStyle = lit; for (let wy = base - h + 2; wy < base - 2; wy += 3) for (let wx = x + 1; wx < x + w - 1; wx += 2) if (Math.random() < 0.3) bgx.fillRect(wx, wy, 1, 1); }
    x += w + rint(0, 2);
  }
}
function starfield(n) { for (let k = 0; k < n; k++) { bgx.fillStyle = pick(['#fff', '#cfe0ff', '#ffe9c4', '#8fa6d8']); const s = pick([1, 1, 1, 2]) / BGS; bgx.fillRect(rnd(GW), rnd(GH), s, s); } }
function clouds(n, c, yMax) { G.clouds = []; for (let k = 0; k < n; k++) G.clouds.push({ x: rnd(GW), y: rnd(GH * 0.04, yMax), w: rnd(14, 34), v: rnd(0.6, 2), c }); }

function wordCells(text, hMax, wMax, sy = 1) {      // sy stretches the letters upward
  const c = document.createElement('canvas'), x = c.getContext('2d', { willReadFrequently: true });
  const font = s => '400 ' + s + 'px "Silkscreen", Impact, "Arial Black", sans-serif';
  let s = Math.max(8, Math.round(hMax)); x.font = font(s); let w = x.measureText(text).width;
  if (w > wMax) { s = Math.max(7, Math.floor(s * wMax / w)); x.font = font(s); w = x.measureText(text).width; }
  c.width = Math.ceil(w) + 4; c.height = Math.ceil(s * 1.4); x.font = font(s); x.fillStyle = '#fff'; x.textBaseline = 'alphabetic'; x.fillText(text, 2, Math.round(s * 1.05));
  const W = c.width, H = c.height, d = x.getImageData(0, 0, W, H).data; let top = H, bot = -1, l = W, r = -1;
  for (let yy = 0; yy < H; yy++) for (let xx = 0; xx < W; xx++) if (d[(yy * W + xx) * 4 + 3] > 120) { if (yy < top) top = yy; if (yy > bot) bot = yy; if (xx < l) l = xx; if (xx > r) r = xx; }
  if (bot < 0) return { w: 0, h: 0, on: () => false, li: () => 0 };
  const edges = []; let acc = 2; for (const chr of text) { acc += x.measureText(chr).width; edges.push(acc - l); }
  const raw = (X, Y) => X >= 0 && X <= r - l && d[((Y + top) * W + X + l) * 4 + 3] > 120;       // one cell thicker, so diagonal strokes hold together
  return { w: r - l + 2, h: Math.round((bot - top + 1) * sy), on: (X, Y) => { const yy = Math.min(bot - top, Math.floor(Y / sy)); return raw(X, yy) || raw(X - 1, yy); }, li: X => { let k = 0; while (k < edges.length - 1 && X >= edges[k]) k++; return k; } };
}
function stampWord(L, x0, y0, m, colf) { for (let y = 0; y < L.h; y++) for (let x = 0; x < L.w; x++) if (L.on(x, y)) put(x0 + x, y0 + y, m, colf(x, y)); }
function billboard(cx, base, L, legH) {          // the word in lights, on a board, on two posts
  const w = L.w + 6, h = L.h + 4, x0 = Math.round(cx - w / 2), y0 = base - legH - h + 1;
  fill(x0 + 2, y0 + h, 2, legH, STEEL, K.steel); fill(x0 + w - 4, y0 + h, 2, legH, STEEL, K.steel);
  fill(x0, y0, w, h, PAINT, rgb(26, 28, 42)); fill(x0, y0, w, 1, STEEL, K.steel); fill(x0, y0 + h - 1, w, 1, STEEL, K.steel);
  stampWord(L, x0 + 3, y0 + 2, LIGHT, x => HUES[L.li(x) % HUES.length]);
  return y0;
}

/* props */
function crate(x, base, s) { const y0 = base - s + 1; fill(x, y0, s, s, WOOD, K.wood, (xx, yy) => (xx === x || xx === x + s - 1 || yy === base || yy === y0) ? 0.68 : (xx - x === yy - y0 ? 0.74 : 0.95 + Math.random() * 0.1)); }
function tnt(x, base) { fill(x, base - 4, 4, 5, TNT, K.tnt, (xx, yy) => yy === base - 2 ? 1.2 : 0.86 + Math.random() * 0.14); }
function barrel(x, base) { fill(x, base - 5, 4, 6, FUEL, rgb(60, 150, 96), (xx, yy) => (yy === base - 4 || yy === base - 1) ? 0.66 : 1); }
function lamp(x, base, h) { fill(x, base - h + 1, 1, h, STEEL, K.steel); fill(x - 1, base - h, 3, 1, LIGHT, K.light); }
function tree(x, base, h) { fill(x, base - h + 1, 2, h, WOOD, mul(K.wood, 0.75), T.wood); disc(x + 0.5, base - h - 2, 4.3, LEAF, K.leaf, T.noise); }
function wheels(x, base, list) { for (const o of list) fill(x + o, base - 1, 2, 2, PAINT, K.tyre); }
function car(x, base) {
  const c = pick(CARC); fill(x, base - 4, 13, 3, PAINT, c); fill(x + 3, base - 7, 7, 3, PAINT, mul(c, 0.86)); fill(x + 4, base - 6, 2, 2, GLASS, K.glass); fill(x + 7, base - 6, 2, 2, GLASS, K.glass);
  wheels(x, base, [2, 9]); put(x + 12, base - 3, LIGHT, K.light); put(x, base - 3, LIGHT, K.red); put(x + 1, base - 2, GAS, mul(c, 0.9)); return 13;
}
function bus(x, base) {
  const c = pick([rgb(250, 190, 30), rgb(220, 60, 50), rgb(60, 150, 230)]); fill(x, base - 10, 26, 9, PAINT, c); fill(x, base - 4, 26, 1, PAINT, mul(c, 0.7));
  for (let k = 0; k < 7; k++) fill(x + 2 + k * 3.4, base - 9, 2, 3, GLASS, K.glass); wheels(x, base, [3, 20]); put(x + 25, base - 3, LIGHT, K.light); put(x + 2, base - 3, GAS, c); return 26;
}
function truck(x, base, tanker) {
  const c = pick(CARC); fill(x + 19, base - 8, 7, 7, PAINT, c); fill(x + 22, base - 7, 3, 2, GLASS, K.glass); fill(x + 17, base - 3, 2, 2, STEEL, K.steel);
  if (tanker) { fill(x, base - 8, 17, 7, FUEL, K.white); fill(x + 2, base - 5, 13, 1, FUEL, rgb(230, 50, 40)); }
  else fill(x, base - 10, 17, 9, STEEL, pick([rgb(60, 110, 160), rgb(160, 70, 60), rgb(70, 140, 100)]), xx => xx % 3 === 0 ? 0.8 : 1);
  wheels(x, base, [2, 6, 21]); put(x + 25, base - 3, LIGHT, K.light); put(x + 20, base - 3, GAS, c); return 26;
}

/* ---------- the six targets ---------- */
function bSign() {
  sky([78, 170, 246], [196, 234, 255]); orb(GW * 0.84, GH * 0.2, 8, '#fff7b8'); orb(GW * 0.2, gy + 34, 60, 'rgb(124,196,126)'); orb(GW * 0.78, gy + 46, 76, 'rgb(104,182,112)'); clouds(5, '255,255,255', GH * 0.3);
  ground(rgb(84, 172, 78), rgb(116, 84, 60));
  const L = wordCells(S.word, GH * 0.42, GW * 0.8, GW < GH ? 2.4 : 1), x0 = (GW - L.w) >> 1, deck = gy - Math.max(15, Math.round(GH * 0.2)), dw = L.w + 10, dx = x0 - 5;
  fill(dx, deck, dw, 2, STEEL, K.steel, T.steel);
  const n = Math.max(2, Math.round(dw / 17)), legs = [];
  for (let k = 0; k <= n; k++) { const lx = Math.round(dx + 1 + k * (dw - 4) / n); legs.push(lx); fill(lx, deck + 2, 2, gy - deck - 2, WOOD, mul(K.wood, 0.85), T.wood); }
  for (let k = 0; k < n; k++) line(legs[k] + 1, deck + 2, legs[k + 1], gy - 1, WOOD, mul(K.wood, 0.7));
  stampWord(L, x0, deck - L.h, BRICK, (x, y) => mul(HUES[L.li(x) % HUES.length], T.brick(x, y)));
  for (let k = 0; k < n; k++) {                 // things stored under the stage
    const a = legs[k] + 3, b = legs[k + 1] - 1, r = Math.random();
    if (b - a < 5) continue;
    if (r < 0.4) { tnt(a + 1, gy - 1); if (b - a > 10) crate(a + 6, gy - 1, 5); }
    else if (r < 0.75) { crate(a, gy - 1, 6); if (b - a > 12) { crate(a + 6, gy - 1, 6); crate(a + 3, gy - 7, 5); } }
    else { barrel(a + 1, gy - 1); if (b - a > 9) barrel(a + 6, gy - 1); }
  }
  const py = deck - L.h - 5;                    // string of lights over the word
  fill(dx, py, 1, deck - py, STEEL, K.steel); fill(dx + dw - 1, py, 1, deck - py, STEEL, K.steel); fill(dx, py, dw, 1, STEEL, mul(K.steel, 0.7));
  for (let x = dx + 3; x < dx + dw - 2; x += 4) put(x, py + 1, LIGHT, pick(HUES));
  if (dx > 22) { const sx = Math.max(3, dx - 20); fill(sx, gy - 10, 14, 10, BRICK, K.brick, T.brick); fill(sx - 1, gy - 12, 16, 2, WOOD, mul(K.wood, 0.7)); fill(sx + 3, gy - 7, 3, 3, GLASS, K.glass); fill(sx + 9, gy - 6, 3, 6, WOOD, mul(K.wood, 0.6)); if (sx > 9) tree(sx - 6, gy - 1, 7); }
  if (GW - (dx + dw) > 26) { const sx = dx + dw + 4; crate(sx, gy - 1, 6); crate(sx + 6, gy - 1, 6); crate(sx + 12, gy - 1, 6); crate(sx + 3, gy - 7, 6); crate(sx + 9, gy - 7, 6); tnt(sx + 7, gy - 13); lamp(Math.min(GW - 3, sx + 21), gy - 1, 14); }
}
function bOffice() {
  sky([116, 184, 240], [216, 238, 250]); orb(GW * 0.14, GH * 0.2, 8, '#fffbd0'); skyline(gy, 'rgb(158,186,220)', GH * 0.2, GH * 0.5, 10, 20, 0); skyline(gy, 'rgb(128,156,198)', GH * 0.08, GH * 0.3, 8, 16, 0); clouds(4, '255,255,255', GH * 0.22);
  ground(rgb(124, 126, 134), rgb(88, 84, 90));
  const bw = Math.min(GW - 8, Math.round(GW * 0.86)), bx = (GW - bw) >> 1, fh = 17, F = clamp(Math.floor((gy - GH * 0.2) / fh), 3, 9), top = gy - F * fh;
  let didSafe = false;
  const desk = (x, b) => {
    fill(x, b - 4, 10, 1, WOOD, K.wood); fill(x, b - 3, 1, 4, WOOD, mul(K.wood, 0.8)); fill(x + 9, b - 3, 1, 4, WOOD, mul(K.wood, 0.8));
    fill(x + 2, b - 9, 5, 4, PAINT, rgb(40, 42, 52)); fill(x + 3, b - 8, 3, 2, LIGHT, pick([rgb(120, 220, 255), rgb(160, 255, 180), rgb(255, 255, 255)])); put(x + 4, b - 5, PAINT, rgb(40, 42, 52));
    const cc = pick(CARC); fill(x + 12, b - 2, 3, 1, PAINT, cc); fill(x + 14, b - 6, 1, 4, PAINT, cc); put(x + 13, b - 1, STEEL, K.steel); put(x + 13, b, STEEL, K.steel); return 15;
  };
  const items = [desk, desk, desk,
    (x, b) => { fill(x, b - 8, 5, 9, STEEL, rgb(122, 132, 148), (xx, yy) => (yy - b) % 3 === 0 ? 0.7 : 1); return 5; },
    (x, b) => { fill(x + 1, b - 1, 3, 2, BRICK, rgb(196, 112, 70)); disc(x + 2, b - 5, 3, LEAF, K.leaf, T.noise); return 5; },
    (x, b) => { fill(x, b - 4, 3, 5, PAINT, K.white); fill(x, b - 8, 3, 4, GLASS, rgb(120, 200, 255)); return 3; },
    (x, b) => { fill(x, b - 11, 7, 12, PAINT, rgb(204, 50, 60)); fill(x + 1, b - 10, 3, 6, LIGHT, rgb(255, 240, 200)); fill(x + 5, b - 9, 1, 2, STEEL, K.steel); return 7; },
    (x, b) => { fill(x, b - 3, 8, 1, WOOD, K.wood); fill(x, b - 2, 1, 3, WOOD, K.wood); fill(x + 7, b - 2, 1, 3, WOOD, K.wood); fill(x + 1, b - 7, 6, 4, PAINT, rgb(212, 212, 216)); fill(x + 2, b - 8, 4, 1, PAINT, rgb(250, 250, 250)); put(x + 3, b - 5, TNT, rgb(60, 60, 70)); return 8; }];
  for (let f = 0; f < F; f++) {
    const cy = gy - (f + 1) * fh, base = gy - f * fh - 1;
    bgx.fillStyle = f % 2 ? 'rgb(72,78,108)' : 'rgb(62,70,98)'; bgx.fillRect(bx, cy + 2, bw, fh - 2); bgx.fillStyle = 'rgba(0,0,0,.18)'; bgx.fillRect(bx, base - 4, bw, 5);
    fill(bx, cy, bw, 2, CONC, K.conc, T.conc);
    for (const wx of [bx, bx + bw - 2]) { fill(wx, cy + 2, 2, fh - 2, CONC, K.conc, T.conc); fill(wx, cy + 5, 2, fh - 9, GLASS, K.glass); }
    for (let x = bx + 12; x < bx + bw - 8; x += 16) fill(x, cy + 2, 4, 1, LIGHT, K.light);
    const cols = []; for (let x = bx + 30; x < bx + bw - 20; x += 34) { fill(x, cy + 2, 2, fh - 2, CONC, mul(K.conc, 0.85)); cols.push(x); }
    let x = bx + 4;
    while (x < bx + bw - 12) {
      const hit = cols.find(c => x <= c + 2 && x + 16 >= c); if (hit !== undefined) { x = hit + 4; continue; }
      let w;
      if (f === F - 1 && !didSafe && x > bx + bw * 0.55) { fill(x, base - 8, 9, 9, STEEL, rgb(72, 82, 98)); fill(x + 2, base - 6, 5, 5, GOLD, K.gold, T.noise); w = 9; didSafe = true; }
      else w = pick(items)(x, base);
      x += w + rint(1, 3);
    }
  }
  fill(bx + 5, top - 3, 7, 3, STEEL, rgb(140, 146, 156), T.steel); fill(bx + bw - 14, top - 4, 8, 4, STEEL, rgb(140, 146, 156), T.steel); fill(bx + bw - 4, top - 12, 1, 12, STEEL, K.steel); put(bx + bw - 4, top - 13, LIGHT, K.red);
  billboard(GW / 2, top - 1, wordCells(S.word, 14, bw * 0.62), 4);
}
function bTraffic() {
  sky([250, 128, 84], [255, 220, 150]); orb(GW * 0.5, gy - GH * 0.16, 16, '#fff3b0'); skyline(gy, 'rgb(214,120,96)', GH * 0.25, GH * 0.6, 9, 18, 0); skyline(gy, 'rgb(150,78,84)', GH * 0.1, GH * 0.38, 8, 16, 'rgb(255,214,120)'); clouds(4, '255,214,190', GH * 0.25);
  ground(rgb(66, 66, 76), rgb(46, 44, 54));
  const deck = gy - Math.round(clamp(GH * 0.3, 26, 46)), n = Math.max(2, Math.round(GW / 44)), pil = [];
  fill(0, deck, GW, 3, CONC, K.conc, T.conc);
  for (let k = 0; k < n; k++) { const p = Math.round((k + 0.5) * GW / n) - 2; pil.push(p); fill(p, deck + 3, 5, gy - deck - 3, CONC, mul(K.conc, 0.9), T.conc); fill(p - 2, deck + 3, 9, 2, CONC, K.conc); }
  for (let x = 0; x < GW; x += 5) put(x, deck - 1, STEEL, K.steel);
  fill(0, deck - 2, GW, 1, STEEL, mul(K.steel, 1.2));
  const jam = (base, lo, hi, blocked) => {
    let x = lo;
    while (x < hi - 13) {
      const r = Math.random(), w = r < 0.6 ? 13 : 26; if (x + w > hi) break;
      const b = blocked.find(p => x <= p + 6 && x + w >= p - 2); if (b !== undefined) { x = b + 8; continue; }
      if (r < 0.6) car(x, base); else if (r < 0.78) bus(x, base); else truck(x, base, r > 0.9);
      x += w + rint(1, 3);
    }
  };
  jam(deck - 1, 1, GW - 1, []);
  const st = GW > 150 ? 34 : 0;                 // a gas station at the left end of the street, when there is room
  if (st) { fill(2, gy - 16, 28, 2, STEEL, K.white); fill(2, gy - 16, 28, 1, PAINT, K.red); fill(5, gy - 14, 1, 14, STEEL, K.steel); fill(26, gy - 14, 1, 14, STEEL, K.steel); fill(10, gy - 6, 3, 6, PAINT, K.red); fill(10, gy - 5, 3, 2, LIGHT, K.light); fill(18, gy - 6, 3, 6, PAINT, K.red); fill(18, gy - 5, 3, 2, LIGHT, K.light); fill(13, gy - 2, 5, 2, FUEL, K.white); }
  jam(gy - 1, st + 1, GW - 1, pil);
  const by = billboard(GW / 2, deck - 3, wordCells(S.word, 13, GW * 0.5), 13); fill(GW / 2 - 3, by - 1, 6, 1, LIGHT, K.light);
  for (let x = 12; x < GW - 6; x += 38) if (Math.abs(x - GW / 2) > 30) lamp(x, deck - 3, 11);
}
function tower(x, w, h, st) {
  const y0 = gy - h; fill(x, y0, w, h, st.m, st.c, st.tex);
  for (let wy = y0 + 3; wy < gy - 5; wy += 5) for (let wx = x + 2; wx + 2 <= x + w - 2; wx += 4) fill(wx, wy, 2, 3, GLASS, Math.random() < st.lit ? K.lit : st.win);
  fill(x + (w >> 1) - 1, gy - 4, 3, 4, WOOD, mul(K.wood, 0.6)); fill(x - 1, y0 - 1, w + 2, 1, st.m, mul(st.c, 0.7));
  return y0 - 1;
}
function bDowntown() {
  sky([16, 20, 54], [110, 60, 120]); starfield(70); orb(GW * 0.78, GH * 0.16, 9, '#f4f1d8'); orb(GW * 0.78 + 3, GH * 0.16 - 2, 7.6, 'rgb(34,32,74)');
  skyline(gy, 'rgb(52,40,92)', GH * 0.3, GH * 0.66, 9, 18, 'rgb(255,200,110)'); skyline(gy, 'rgb(36,30,70)', GH * 0.12, GH * 0.4, 8, 16, 'rgb(120,200,255)'); clouds(3, '150,120,190', GH * 0.2);
  ground(rgb(70, 72, 84), rgb(48, 46, 58));
  const styles = [{ m: CONC, c: rgb(142, 148, 164), tex: T.conc, win: rgb(52, 76, 116), lit: 0.45 }, { m: BRICK, c: K.brick, tex: T.brick, win: rgb(60, 84, 116), lit: 0.35 },
    { m: STEEL, c: rgb(70, 98, 136), tex: T.steel, win: rgb(120, 200, 236), lit: 0.22 }, { m: CONC, c: rgb(200, 184, 152), tex: T.conc, win: rgb(64, 88, 116), lit: 0.5 }, { m: BRICK, c: rgb(124, 86, 116), tex: T.brick, win: rgb(56, 72, 112), lit: 0.4 }];
  let x = 3, best = null, prev = null; const crane = GW > 120, end = GW - (crane ? 11 : 3);
  while (x < end - 13) {
    let w = pick([14, 18, 18, 22, 26]); while (x + w > end && w > 14) w -= 4; if (x + w > end) break;
    const h = 5 * rint(Math.round(GH * 0.06), Math.round(GH * 0.15)) + 4, st = pick(styles), top = tower(x, w, h, st), r = Math.random();
    if (r < 0.3) { const ah = rint(5, 11); fill(x + (w >> 1), top - ah, 1, ah, STEEL, K.steel); put(x + (w >> 1), top - ah - 1, LIGHT, K.red); }
    else if (r < 0.55) { fill(x + 3, top - 3, 1, 3, STEEL, K.steel); fill(x + 8, top - 3, 1, 3, STEEL, K.steel); fill(x + 2, top - 8, 8, 5, WOOD, K.wood, T.wood); fill(x + 1, top - 9, 10, 1, WOOD, mul(K.wood, 0.6)); }
    else if (r < 0.8) { fill(x + 2, top - 2, 4, 2, STEEL, rgb(140, 146, 156)); fill(x + w - 7, top - 3, 5, 3, STEEL, rgb(140, 146, 156)); }
    if (prev && prev.gap > 1 && Math.random() < 0.6) { const by = gy - Math.min(prev.h, h) + rint(6, 12); fill(prev.x, by, prev.gap, 1, STEEL, K.steel); fill(prev.x, by + 1, prev.gap, 3, GLASS, K.glass); fill(prev.x, by + 4, prev.gap, 1, STEEL, K.steel); }
    if (!best || Math.abs(x + w / 2 - GW / 2) < Math.abs(best.cx - GW / 2)) best = { cx: x + w / 2, top, w };
    const gap = rint(1, 4); prev = { x: x + w, gap, h }; x += w + gap;
  }
  if (best) billboard(best.cx, best.top - 1, wordCells(S.word, 12, Math.max(24, best.w * 1.7)), 3);
  if (crane) {
    const mx = GW - 8, jy = Math.round(GH * 0.1), jl = Math.min(44, Math.round(GW * 0.2)), yc = rgb(240, 190, 40), yd = rgb(200, 150, 30);
    for (let y = jy; y < gy; y++) { put(mx, y, STEEL, yc); put(mx + 2, y, STEEL, yc); if (y % 2) put(mx + 1, y, STEEL, yd); }
    fill(mx - jl, jy, jl + 7, 1, STEEL, yc); fill(mx - jl, jy + 2, jl + 3, 1, STEEL, yc); for (let q = mx - jl; q < mx; q += 2) put(q, jy + 1, STEEL, yd);
    fill(mx + 3, jy + 1, 4, 4, CONC, K.conc); const hx = mx - jl + 4; fill(hx, jy + 3, 1, 9, STEEL, rgb(60, 60, 70)); crate(hx - 3, jy + 18, 7);
  }
}
function bFactory() {
  sky([70, 78, 52], [190, 170, 96]); orb(GW * 0.7, GH * 0.24, 11, 'rgb(236,220,150)'); skyline(gy, 'rgb(120,118,78)', GH * 0.12, GH * 0.34, 12, 26, 0);
  for (let k = 0; k < 5; k++) { bgx.fillStyle = 'rgb(104,102,70)'; bgx.fillRect(rnd(GW), gy - GH * rnd(0.4, 0.6), 3, GH); }
  clouds(5, '150,146,96', GH * 0.3);
  ground(rgb(88, 84, 76), rgb(60, 54, 52));
  const wide = GW > GH * 1.1, hx = 4, hw = Math.round(GW * (wide ? 0.44 : 0.9)) - 4, hh = Math.round(clamp(GH * 0.4, 34, 54)), hy = gy - hh;
  bgx.fillStyle = 'rgb(54,46,48)'; bgx.fillRect(hx, hy, hw, hh);
  fill(hx, hy, hw, 3, CONC, K.conc, T.conc); fill(hx, hy + 3, 5, hh - 3, BRICK, K.brick, T.brick); fill(hx + hw - 5, hy + 3, 5, hh - 3, BRICK, K.brick, T.brick);
  fill(hx + 1, hy + 9, 3, 9, GLASS, K.glass); fill(hx + hw - 4, hy + 9, 3, 9, GLASS, K.glass);
  for (let x = hx + 22; x < hx + hw - 16; x += 24) fill(x, hy + 3, 3, hh - 3, STEEL, K.steel, T.steel);
  for (let x = hx + 8; x < hx + hw - 8; x += 12) { fill(x, hy + 3, 1, 3, STEEL, K.steel); fill(x - 1, hy + 6, 3, 1, LIGHT, K.light); }
  const stock = base => { let x = hx + 6;
  while (x < hx + hw - 26) {
    const r = Math.random(); let w = 10;
    if ((x - hx) % 24 > 10 && (x - hx) % 24 < 22) { x += 3; continue; }
    if (r < 0.3) { fill(x, base - 9, 9, 10, STEEL, rgb(84, 120, 110), T.steel); fill(x + 2, base - 7, 2, 2, LIGHT, rgb(120, 255, 140)); fill(x + 5, base - 7, 2, 2, LIGHT, K.red); fill(x + 3, base - 13, 3, 4, STEEL, K.steel); }
    else if (r < 0.5) { crate(x, base, 6); crate(x + 1, base - 6, 5); w = 7; }
    else if (r < 0.68) { tnt(x, base); tnt(x + 4, base); tnt(x + 2, base - 5); w = 8; }
    else if (r < 0.84) { barrel(x, base); barrel(x + 5, base); w = 9; }
    else { fill(x, base - 5, 12, 1, STEEL, K.steel); fill(x, base - 4, 1, 5, STEEL, K.steel); fill(x + 11, base - 4, 1, 5, STEEL, K.steel); crate(x + 1, base - 6, 4); crate(x + 7, base - 6, 4); w = 12; }
    x += w + rint(1, 3);
  } };
  const mz = hy + Math.round(hh * 0.5), base = gy - 1; stock(base); fill(hx + 3, mz, hw - 6, 2, CONC, K.conc, T.conc); stock(mz - 1);
  fill(hx + hw - 15, base - 9, 10, 10, STEEL, rgb(64, 72, 88)); fill(hx + hw - 13, base - 7, 6, 6, GOLD, K.gold, T.noise);
  billboard(hx + hw / 2, hy - 1, wordCells(S.word, 13, hw * 0.7), 9);
  const stackAt = (sx, h) => { const y0 = gy - h; fill(sx, y0, 6, h, BRICK, K.brick, (xx, yy) => (yy - y0 < 9 && ((yy - y0) / 3 | 0) % 2 === 0) ? 1.35 : T.brick(xx, yy)); clr(sx + 2, y0, 2, 4); G.smokers.push({ i: (y0 + 5) * GW + sx + 2, x: sx + 3, y: y0 }); };
  if (wide) {
    const rx = hx + hw + 5;
    stackAt(rx, Math.round(GH * 0.66)); stackAt(rx + 10, Math.round(GH * 0.54));
    let tx = rx + 22; const py = gy - 30;
    while (tx + 15 < GW - 2) {
      if (Math.random() < 0.5) { disc(tx + 7, gy - 13, 7, FUEL, K.white, (xx, yy) => yy === gy - 13 ? 0.5 : 0.92 + Math.random() * 0.1); fill(tx + 2, gy - 7, 1, 7, STEEL, K.steel); fill(tx + 12, gy - 7, 1, 7, STEEL, K.steel); fill(tx + 7, py, 1, 10, STEEL, K.steel); }
      else { fill(tx + 1, gy - 26, 12, 26, STEEL, rgb(150, 156, 166), xx => xx % 4 === 0 ? 0.82 : 1); fill(tx + 3, gy - 24, 8, 22, FUEL, rgb(214, 96, 40)); fill(tx + 7, py, 1, 4, STEEL, K.steel); }
      tx += 17;
    }
    fill(rx + 16, py, tx - rx - 25, 1, STEEL, rgb(170, 120, 60)); fill(rx + 16, py, 1, 30, STEEL, rgb(170, 120, 60));
  } else { stackAt(hx + 8, Math.round(GH * 0.7)); stackAt(hx + hw - 16, Math.round(GH * 0.6)); }
}
function bWorld() {
  bgx.fillStyle = 'rgb(8,8,22)'; bgx.fillRect(0, 0, GW, GH); G.sky = ['rgb(8,8,22)', 'rgb(8,8,22)']; G.floor = 'rgb(8,8,22)';
  for (let k = 0; k < 5; k++) { const g = bgx.createRadialGradient(0, 0, 0, 0, 0, 1), r = rnd(20, 50); g.addColorStop(0, pick(['rgba(110,60,170,.32)', 'rgba(40,90,170,.3)', 'rgba(170,60,110,.22)'])); g.addColorStop(1, 'rgba(0,0,0,0)'); bgx.save(); bgx.translate(rnd(GW), rnd(GH)); bgx.scale(r, r * 0.7); bgx.fillStyle = g; bgx.fillRect(-1, -1, 2, 2); bgx.restore(); }
  starfield(160);
  const R = Math.round(Math.min(GW, GH) * 0.37), cx = GW >> 1, cy = Math.round(GH * 0.54), p1 = rnd(TAU), p2 = rnd(TAU), p3 = rnd(TAU); G.cx = cx; G.cy = cy;
  const landAt = a => Math.sin(a * 3 + p1) + 0.6 * Math.sin(a * 7 + p2) + 0.3 * Math.sin(a * 13 + p3) > 0.05;
  for (let y = cy - R; y <= cy + R; y++) for (let x = cx - R; x <= cx + R; x++) {
    const d = Math.hypot(x - cx, y - cy); if (d > R + 0.3) continue; const a = Math.atan2(y - cy, x - cx);
    if (d < 2.2) { put(x, y, BED, rgb(255, 255, 240)); G.anchors.push(y * GW + x); }
    else if (d < R * 0.22) put(x, y, CORE, mul(rgb(255, 226, 120), T.flat()));
    else if (d < R * 0.52) put(x, y, MAGMA, mul(rgb(240, 96 + 60 * Math.sin(d * 1.3 + a * 5), 36), T.noise()));
    else if (d < R - 3) put(x, y, ROCK, mul(Math.floor(d) % 5 === 0 ? rgb(104, 82, 70) : rgb(128, 100, 82), T.flat()));
    else if (Math.abs(Math.sin(a)) > 0.93 && y < cy) put(x, y, PAINT, mul(K.white, T.flat()));
    else if (landAt(a)) put(x, y, LEAF, mul(d > R - 1 ? rgb(84, 190, 84) : rgb(60, 150, 70), T.flat()));
    else put(x, y, PAINT, mul(d > R - 1.2 ? rgb(70, 150, 240) : rgb(40, 104, 210), T.flat()));
  }
  for (let k = 0; k < 7; k++) { const a = rnd(TAU), d = rnd(R * 0.6, R * 0.85); disc(cx + Math.cos(a) * d, cy + Math.sin(a) * d, 2.2, FUEL, rgb(30, 28, 34)); }
  for (let k = 0; k < 10; k++) { const a = rnd(TAU), d = rnd(R * 0.55, R * 0.9); disc(cx + Math.cos(a) * d, cy + Math.sin(a) * d, 1.2, GOLD, K.gold); }
  for (let k = 0; k < 26; k++) { const a = rnd(TAU); if (!landAt(a) || (Math.abs(Math.sin(a)) > 0.9 && Math.sin(a) < 0)) continue; const h = rint(2, 6), c = pick([K.conc, rgb(200, 184, 152), rgb(142, 148, 164)]); for (let q = -1; q <= h; q += 0.5) for (const o of [-0.9 / R, 0, 0.9 / R]) put(Math.round(cx + Math.cos(a + o) * (R + q)), Math.round(cy + Math.sin(a + o) * (R + q)), (q | 0) % 2 ? GLASS : CONC, (q | 0) % 2 ? K.lit : c); }
  const L = wordCells(S.word, 10, R * 1.5), fy = cy - R - 12; fill(cx, fy, 1, 13, STEEL, K.steel); fill(cx + 1, fy, L.w + 4, L.h + 4, PAINT, rgb(26, 28, 42)); stampWord(L, cx + 3, fy + 2, LIGHT, x => HUES[L.li(x) % HUES.length]);
  const wide = GW > GH, mr = Math.max(5, Math.round(R * 0.2)), mx = wide ? cx + Math.round(R * 1.9) : cx + Math.round(R * 0.7), my = wide ? cy - Math.round(R * 0.5) : cy - R - mr - 22;
  disc(mx, my, mr, ROCK, rgb(170, 170, 178), T.flat); disc(mx - 2, my - 1, 1.6, ROCK, rgb(120, 120, 130)); disc(mx + 2, my + 3, 1.2, ROCK, rgb(120, 120, 130)); put(mx, my, BED, rgb(200, 200, 210)); G.anchors.push(my * GW + mx);
}
const SCENES = [
  { name: 'The Sign', price: 0, mult: 1, hp: 1, build: bSign, tip: 'Your word in giant bricks' },
  { name: 'The Office', price: 15000, mult: 3, hp: 1.6, build: bOffice, tip: 'Desks, printers and a safe' },
  { name: 'Traffic Jam', price: 400000, mult: 9, hp: 2.6, build: bTraffic, tip: 'Cars set each other off' },
  { name: 'Downtown', dark: true, price: 6000000, mult: 28, hp: 4.2, build: bDowntown, tip: 'Cut a tower at the base' },
  { name: 'The Factory', price: 60000000, mult: 150, hp: 8, build: bFactory, tip: 'Fuel tanks everywhere' },
  { name: 'The Whole World', price: 1000000000, mult: 600, hp: 12, build: bWorld, space: true, tip: 'Crack the planet open' }];
const LVL_V = 0.25, LVL_HP = 0.2;
/* every level after the first brings a twist, and a new time of day or weather */
const TWISTS = [
  { id: 'keg', name: 'POWDER KEG', tip: 'TNT packed inside. Set off a chain.' },
  { id: 'moon', name: 'MOON GRAVITY', tip: 'Everything floats down slowly.' },
  { id: 'gold', name: 'GOLD RUSH', tip: 'Gold bars hidden inside. Dig them out.' },
  { id: 'glass', name: 'GLASS HOUSE', tip: 'Most of it is glass now. Shatter it.' },
  { id: 'meteors', name: 'METEOR SHOWER', tip: 'Free meteors keep falling from the sky.' },
  { id: 'trial', name: 'FREE TRIAL', tip: '' },
  { id: 'wood', name: 'MATCHSTICKS', tip: 'All wood now. Fire spreads like crazy.' },
  { id: 'jackpot', name: 'JACKPOT', tip: 'Everything pays double on this level.' },
  { id: 'frenzy', name: 'RAGE FRENZY', tip: 'Rage fills twice as fast. More nukes.' }];
const TW = id => TWISTS.find(t => t.id === id);
function twistFor(k, lv) {
  if (!lv) return null;
  let t = TWISTS[(lv - 1 + k * 4) % TWISTS.length];
  if (t.id === 'moon' && SCENES[k].space) t = TW('gold');
  if (t.id === 'trial' && WEAPONS.every(w => S.own[w.id])) t = TW('jackpot');
  return t;
}
const MOODS = [null, 'dusk', 'night', 'storm', 'snow'];
const MOOD_TINT = { dusk: 'rgb(255,178,138)', night: 'rgb(96,104,176)', storm: 'rgb(140,150,168)', snow: 'rgb(214,226,250)' };
function moodFor(k, lv) { if (!lv || SCENES[k].space) return null; let m = MOODS[(lv + k) % MOODS.length]; if (m === 'night' && SCENES[k].dark) m = 'storm'; return m; }
function structCells() { const a = []; for (let i = 0; i < N; i++) { const m = mat[i]; if (m > 2 && m !== LIGHT && m !== GOLD && MAT[m].val) a.push(i); } return a; }
function sprinkle(m, col, bw, bh, stripe) {   // blocks of one material, only where something is already built
  const cells = structCells(); if (!cells.length) return [];
  const n = clamp(Math.round(cells.length / 300), 8, 30), out = [];
  for (let q = 0; q < n; q++) {
    const i = pick(cells), x0 = i % GW - (bw >> 1), y0 = ((i / GW) | 0) - (bh >> 1);
    for (let y = y0; y < y0 + bh; y++) for (let x = x0; x < x0 + bw; x++) {
      if (x < 0 || y < 0 || x >= GW || y >= GH) continue;
      const j = y * GW + x, mj = mat[j]; if (mj === BED || mj === DIRT) continue;   // whole blocks, even across gaps, so they are easy to spot
      mat[j] = m; hp[j] = MAT[m].hp * G.hpMul; px[j] = mul(col, y === y0 ? 1.3 : stripe && y === y0 + (bh >> 1) ? 1.45 : 0.9 + Math.random() * 0.15); out.push(j);
    }
  }
  return out;
}
function recast(m, tint, chance) {            // turn solid materials into another one, keeping a hint of their colour
  for (let i = 0; i < N; i++) {
    const o = mat[i]; if (!(o === BRICK || o === CONC || o === PAINT || o === STEEL || o === ROCK) || Math.random() > chance) continue;
    const c = px[i]; mat[i] = m; hp[i] = MAT[m].hp * G.hpMul;
    const f = m === WOOD ? T.wood(i % GW) : 1, a = m === WOOD ? 0.72 : 0.5;
    px[i] = mul(rgb(lerp(c & 255, tint & 255, a), lerp(c >> 8 & 255, tint >> 8 & 255, a), lerp(c >> 16 & 255, tint >> 16 & 255, a)), f);
  }
}
function applyTwist(t) {
  G.trial = null; G.twistTip = t ? t.tip : ''; G.grav = GRAV; G.metT = 2; G.glints = [];
  if (!t) return;
  if (t.id === 'keg') sprinkle(TNT, K.tnt, 3, 4, true);
  else if (t.id === 'gold') G.glints = sprinkle(GOLD, K.gold, 5, 2);
  else if (t.id === 'glass') recast(GLASS, K.glass, 0.8);
  else if (t.id === 'wood') recast(WOOD, K.wood, 0.85);
  else if (t.id === 'moon') G.grav = GRAV * 0.28;
  else if (t.id === 'trial') { const w = WEAPONS.find(q => !S.own[q.id]); G.trial = w.id; S.cur = w.id; G.twistTip = 'Try the ' + w.name + ' free on this level.'; }
}
function weather(m) {
  G.drops = [];
  const n = m === 'storm' ? 150 : m === 'snow' ? 110 : 0;
  for (let k = 0; k < n; k++) G.drops.push({ x: rnd(GW), y: rnd(GH), v: m === 'storm' ? rnd(110, 150) : rnd(6, 13), ph: rnd(TAU) });
}
const owns = id => !!S.own[id] || G.trial === id;
const bestOwned = () => { let b = 'blaster'; for (const w of WEAPONS) if (S.own[w.id]) b = w.id; return b; };
const UPS = [
  { id: 'power', name: 'Power', base: 1000, g: 1.62, max: 30, ef: l => 'Damage <b>+' + l * 15 + '%</b>' },
  { id: 'blast', name: 'Blast size', base: 5000, g: 2.1, max: 15, ef: l => 'Radius <b>+' + l * 3 + '%</b>' },
  { id: 'cash', name: 'Payout', base: 1500, g: 1.6, max: 30, ef: l => 'Cash <b>+' + l * 10 + '%</b>' },
  { id: 'rage', name: 'Short fuse', base: 8000, g: 2.6, max: 10, ef: l => 'Rage fills <b>+' + l * 5 + '%</b> faster' }];
const costOf = u => Math.floor(u.base * Math.pow(u.g, S.up[u.id]));
function calcStats() {
  const sc = SCENES[S.scene], lv = S.lvl[S.scene];
  G.mult = sc.mult * (1 + LVL_V * lv) * (1 + 0.1 * S.up.cash); G.pow = 1 + 0.15 * S.up.power; G.rad = 1 + 0.03 * S.up.blast; G.rg = 2.2 * (1 + 0.05 * S.up.rage);
  if (G.twist && G.twist.id === 'jackpot') G.mult *= 2;
  if (G.twist && G.twist.id === 'frenzy') G.rg *= 2;
}
function build() {
  sizeGrid();
  const sc = SCENES[S.scene];
  chunks = []; parts = []; fx = []; floats = []; shots = []; booms = []; holes = []; nk = null; SUCK = null;
  G.hpMul = sc.hp * (1 + LVL_HP * S.lvl[S.scene]); G.space = !!sc.space; G.anchors = []; G.smokers = []; G.clouds = []; gy = sc.space ? GH : GH - 6;
  sc.build();
  if (!S.own[S.cur]) S.cur = bestOwned();
  G.twist = twistFor(S.scene, S.lvl[S.scene]); G.mood = moodFor(S.scene, S.lvl[S.scene]); applyTwist(G.twist); weather(G.mood);
  let t = 0, v = 0; for (let i = 0; i < N; i++) { const p = MAT[mat[i]]; if (p.val) { t++; v += p.val; } }
  G.total = G.left = Math.max(1, t); G.value = v; G.time = 0; G.sceneCash = 0; G.wt = 0; G.burstAcc = 0; G.pend = 0; G.pn = 0; G.pxs = G.pys = 0; G.rage = Math.min(G.rage, 0.5);
  calcStats(); pxDirty = true; dirty = true; aim.lx = aim.x; aim.ly = aim.y;
}

/* ======================= weapons ======================= */
const WEAPONS = [
  { id: 'blaster', name: 'Blaster', price: 0, cd: 0.1, ic: 'M3 8h15v4h-6l-1 2H8v5H4v-7H3z' },
  { id: 'shotgun', name: 'Shotgun', price: 400, cd: 0.42, ic: 'M2 9h19v3h-9l-2 2H7l-1 5H3l1-7H2z' },
  { id: 'minigun', name: 'Minigun', price: 3000, cd: 0.034, ic: 'M2 7h13M2 11h13M2 15h13M15 5h5v12h-5z' },
  { id: 'rocket', name: 'Rockets', price: 30000, cd: 0.34, ic: 'M12 2l4 6v8H8V8zM8 13l-3 4h3M16 13l3 4h-3M10 19h4l-2 3z' },
  { id: 'bomb', name: 'Bombs', price: 200000, cd: 0.22, ic: 'M5 10h10v10H5zM10 10V6h5M17 4l2-2M19 6h2' },
  { id: 'flame', name: 'Flames', price: 1200000, hold: true, ic: 'M12 2l2 5 4 3v6l-3 5H9l-3-5v-5l3-2v3l2-3z' },
  { id: 'laser', name: 'Death ray', price: 8000000, hold: true, ic: 'M3 21L15 9M15 4v3M20 9h-3M19 5l-2 2M11 5l2 2M19 13l-2-2' },
  { id: 'bolt', name: 'Thunder', price: 50000000, cd: 0.5, ic: 'M13 2L5 13h6l-2 9 10-13h-7z' },
  { id: 'meteor', name: 'Meteor', price: 300000000, cd: 0.9, ic: 'M5 12h8v8H5zM15 10l6-6M12 8l4-5M17 14l4-2' },
  { id: 'hole', name: 'Black hole', price: 3000000000, cd: 4.5, ic: 'M9 9h6v6H9zM12 3h9v9M12 21H3v-9' }];
const WMAP = {}, cool = {}; WEAPONS.forEach(w => { WMAP[w.id] = w; cool[w.id] = 0; });
const muzzle = () => [GW / 2, GH + 4];
function tracer(x, y, c, w) { const m = muzzle(); fx.push({ k: 1, x0: m[0] + rnd(-2, 2), y0: m[1], x1: x, y1: y, life: 0.07, max: 0.07, w, c }); }
const FLAMES = ['#ffd34d', '#ff9b2f', '#ff5a1f'];
const FIRE = {
  blaster(x, y) { blast(x, y, 3.4, 6); tracer(x, y, '#ffe9a0', 2.2); sparks(x, y, 4); SND.shot(); G.kick = 0.3; },
  shotgun(x, y) { for (let k = 0; k < 9; k++) { const a = rnd(TAU), d = Math.sqrt(Math.random()) * 8, X = x + Math.cos(a) * d, Y = y + Math.sin(a) * d; blast(X, Y, 2.6, 6); tracer(X, Y, '#ffd27a', 1.4); } sparks(x, y, 12, '#ffd27a', 60); SND.shotgun(); shake(0.3); G.kick = 1; },
  minigun(x, y) { const X = x + rnd(-2.6, 2.6), Y = y + rnd(-2.6, 2.6); blast(X, Y, 2.3, 4.2); tracer(X, Y, '#fff3c4', 1.4); if (Math.random() < 0.5) sparks(X, Y, 2); SND.mini(); G.kick = 0.25; shake(0.06); },
  rocket(x, y) { const m = muzzle(); shots.push({ k: 'rocket', x: m[0] + rnd(-40, 40), y: m[1] + 4, tx: x, ty: y, t: 0, d: 0.26 }); SND.whoosh(); G.kick = 0.6; },
  bomb(x, y) { shots.push({ k: 'bomb', x, y, vy: 0, t: 0.95, stuck: false }); SND.beep(); },
  flame(x, y, dt) {
    G.flameOn = true; blast(x + rnd(-2, 2), y + rnd(-2, 2), 4.6, 60 * dt, true);
    const m = muzzle(); for (let k = 0; k < 3; k++) { const u = Math.random(); P(3, lerp(m[0], x, u) + rnd(-1, 1), lerp(m[1], y, u) + rnd(-1, 1), rnd(-6, 6), rnd(-12, 2), rnd(0.12, 0.3), 0.8 + u * 2.2, pick(FLAMES)); }
    for (let k = 0; k < 2; k++) P(3, x + rnd(-3, 3), y + rnd(-3, 3), rnd(-10, 10), rnd(-26, -6), rnd(0.2, 0.5), rnd(1.6, 3), pick(FLAMES));
  },
  laser(x, y, dt) {
    G.laserOn = true; const dx = x - aim.lx, dy = y - aim.ly, n = clamp(Math.ceil(Math.hypot(dx, dy) / 1.4), 1, 14);
    for (let k = 1; k <= n; k++) blast(aim.lx + dx * k / n, aim.ly + dy * k / n, 2.3, Math.max(420 * dt, 6), true);
    G.beam = [x, y]; if (Math.random() < 0.7) sparks(x, y, 2, '#ff8aa0', 50); if (Math.random() < 0.2) smoke(x, y, 1, '#33333a', 1.5);
  },
  bolt(x, y) {
    const pts = [], bx = x + rnd(-22, 22); for (let k = 0; k <= 9; k++) pts.push([lerp(bx, x, k / 9) + (k < 9 ? rnd(-4, 4) : 0), lerp(-3, y, k / 9)]);
    fx.push({ k: 3, pts, life: 0.24, max: 0.24, w: 3 }); explode(x, y, 7, 26, true);
    for (let f = 0; f < 5; f++) {             // forks crawl through whatever is solid
      let fxx = x, fyy = y, a = rnd(TAU); const pp = [[fxx, fyy]];
      for (let s = 0; s < 20; s++) {
        let ok = false;
        for (let tr = 0; tr < 4 && !ok; tr++) { const na = a + rnd(-0.9, 0.9), nx = fxx + Math.cos(na) * 1.7, ny = fyy + Math.sin(na) * 1.7; if (nx < 0 || ny < 0 || nx >= GW || ny >= GH) continue; if (mat[(ny | 0) * GW + (nx | 0)] > 1 || s < 3) { a = na; fxx = nx; fyy = ny; ok = true; } }
        if (!ok) break; blast(fxx, fyy, 1.9, 20, true); if (s % 3 === 2) pp.push([fxx, fyy]);
      }
      pp.push([fxx, fyy]); fx.push({ k: 3, pts: pp, life: 0.2, max: 0.2, w: 1.5 });
    }
    flash(0.3); shake(0.6); SND.thunder();
  },
  meteor(x, y) { shots.push({ k: 'meteor', x: x + (Math.random() < 0.5 ? -1 : 1) * GH * rnd(0.5, 0.9), y: -14, tx: x, ty: y, t: 0, d: 0.5 }); SND.fall(); },
  hole(x, y) { holes.push({ x, y, t: 0, d: 3.4, R: 9 }); SND.hole(); }
};
function launchNuke() {
  if (G.state !== 'play') return;
  if (G.rage < 1) { toast('Smash more to charge the nuke'); SND.nope(); return; }
  G.rage = 0; S.nukes++; const x = aim.seen ? clamp(aim.x, 10, GW - 10) : GW / 2, y = G.space ? G.cy : (aim.seen ? clamp(aim.y, 10, gy - 2) : gy - 12);
  shots.push({ k: 'nuke', x, y: -16, tx: x, ty: y, t: 0, d: 0.75 }); SND.fall(); banner('NUKE AWAY', '#ff3b30', 1);
}
function weaponTick(dt) {
  for (const w of WEAPONS) if (cool[w.id] > 0) cool[w.id] -= dt;
  G.beam = null; G.flameOn = G.laserOn = false;
  if (!aim.down || G.state !== 'play') { aim.lx = aim.x; aim.ly = aim.y; return; }
  const w = WMAP[S.cur], x = clamp(aim.x, 0, GW - 1), y = clamp(aim.y, 0, GH - 1);
  if (w.hold) FIRE[w.id](x, y, dt);
  else { let n = 0; while (cool[w.id] <= 0 && n++ < 3) { FIRE[w.id](x, y); cool[w.id] += w.cd; } }
  aim.lx = x; aim.ly = y;
}
function shotsTick(dt) {
  for (let k = shots.length - 1; k >= 0; k--) {
    const s = shots[k]; let done = false;
    if (s.k === 'bomb') {
      if (!s.stuck) {
        const X = Math.round(s.x), Y = Math.round(s.y), at = (xx, yy) => xx >= 0 && yy >= 0 && xx < GW && yy < GH && mat[yy * GW + xx] !== 0;
        if (G.space || Y >= GH - 1 || at(X, Y) || at(X, Y + 1) || at(X - 1, Y) || at(X + 1, Y) || at(X, Y - 1)) s.stuck = true; else { s.vy = Math.min(60, s.vy + G.grav * dt); s.y += s.vy * dt; }
      }
      s.t -= dt; if (s.t <= 0) { explode(s.x, s.y, 10, 18); done = true; }
    } else {
      s.t += dt; const u = Math.min(1, s.t / s.d); s.cx = lerp(s.x, s.tx, u); s.cy = lerp(s.y, s.ty, u);
      if (s.k === 'rocket') { if (Math.random() < 0.8) P(2, s.cx, s.cy, rnd(-4, 4), rnd(-4, 4), rnd(0.2, 0.5), rnd(0.8, 1.6), '#c9c2b6'); if (u >= 1) { explode(s.tx, s.ty, 9, 13); done = true; } }
      else if (s.k === 'meteor') { for (let q = 0; q < 4; q++) P(3, s.cx + rnd(-2.5, 2.5), s.cy + rnd(-2.5, 2.5), rnd(-8, 8), rnd(-8, 8), rnd(0.3, 0.75), rnd(2.5, 5), pick(FLAMES)); if (u >= 1) { explode(s.tx, s.ty, 17, 44); sparks(s.tx, s.ty, 30, '#ffb04a', 120); flash(0.3); shake(1.5); done = true; } }
      else if (u >= 1) { nk = { x: s.tx, y: s.ty, t: 0, r: 0 }; flash(1); shake(2.2); G.slow = 1.1; SND.nuke(); done = true; }
    }
    if (done) { shots[k] = shots[shots.length - 1]; shots.pop(); }
  }
  for (let k = booms.length - 1; k >= 0; k--) { const b = booms[k]; b.t -= dt; if (b.t <= 0) { booms[k] = booms[booms.length - 1]; booms.pop(); explode(b.x, b.y, b.r / G.rad, b.r * 0.75 * G.hpMul / G.pow); } }
  if (nk) {
    nk.t += dt; const R = 32 * Math.min(1, nk.t / 0.5);
    if (R - nk.r >= 5 || (R >= 32 && nk.r < 32)) { nk.r = R; blast(nk.x, nk.y, R / G.rad, 30 * G.hpMul / G.pow + 30, true, true); fx.push({ k: 0, x: nk.x, y: nk.y, r: R * 1.6, life: 0.35, max: 0.35 }); }
    if (nk.t < 1.3) { for (let q = 0; q < 3; q++) P(3, nk.x + rnd(-7, 7), nk.y - nk.t * 34 + rnd(-5, 5), rnd(-16, 16), rnd(-34, -8), rnd(0.4, 0.95), rnd(3, 6.5), pick(['#ffd34d', '#ff9b2f', '#ff5a1f', '#fff1a8'])); if (Math.random() < 0.6) P(2, nk.x + rnd(-10, 10), nk.y - nk.t * 30, rnd(-10, 10), rnd(-20, -6), rnd(1, 2.2), rnd(4, 8), '#2b2b31'); }
    if (nk.t > 1.4) nk = null;
  }
  for (let k = holes.length - 1; k >= 0; k--) {
    const h = holes[k]; h.t += dt; const R = (9 + 21 * Math.min(1, h.t / 1.6)) * G.rad; h.R = R; SUCK = h;
    for (let q = 0, tries = COARSE ? 170 : 300; q < tries; q++) {
      const a = rnd(TAU), d = Math.sqrt(Math.random()) * R, x = Math.round(h.x + Math.cos(a) * d), y = Math.round(h.y + Math.sin(a) * d); if (x < 0 || y < 0 || x >= GW || y >= GH) continue;
      const i = y * GW + x, m = mat[i]; if (m < 2) continue; const dm = 16 * G.pow * (1.25 - d / R); if (hp[i] <= dm) kill(i, x, y, h.x, h.y, 1); else hp[i] -= dm;
    }
    SUCK = null;
    for (const c of chunks) { const dx = c.x + c.w / 2 - h.x, dy = c.y + c.h / 2 - h.y, d = Math.hypot(dx, dy) || 1; if (d < R * 1.6) { c.vx -= dx / d * 60 * dt; c.vy -= dy / d * 150 * dt; if (d < 6) hitChunk(c, h.x, h.y, 7, 40); } }
    if (h.t >= h.d) { explode(h.x, h.y, 13, 40, false); fx.push({ k: 0, x: h.x, y: h.y, r: R * 1.3, life: 0.5, max: 0.5, c: '190,120,255' }); flash(0.35); holes[k] = holes[holes.length - 1]; holes.pop(); }
  }
}

/* ======================= flow ======================= */
function startScene(k) {
  S.scene = k; build(); G.state = 'play'; aim.down = false;
  $('panel').hidden = true; $('title').hidden = true; $('hud').hidden = false; $('bar').classList.remove('off');
  banner(SCENES[k].name.toUpperCase() + (S.lvl[k] ? ' LV ' + (S.lvl[k] + 1) : ''), '#fff', G.twist ? 2.4 : 1.3, G.twist ? 'NEW: ' + G.twist.name : ''); persist(); uiNow();
  if (G.twist && !BOT) toast(G.twistTip);
}
function startGame() {
  const w = ($('word').value || '').toUpperCase().replace(/[^A-Z0-9 !?&'-]/g, '').trim().slice(0, 9) || 'MONDAY';
  S.word = w; audioInit(); SND.unlock(); startScene(S.scene);
  if (!S.wipes) toast(COARSE ? 'Touch and hold to fire' : 'Hold the mouse button to fire');
}
function startWipe() {
  G.state = 'wipe'; G.wt = 0; G.wx = 0; aim.down = false; banner(pick(['TOTAL WIPEOUT!', 'FLATTENED!', 'DEMOLISHED!', 'NOTHING LEFT!']), '#ffd400', 2.3); SND.wipe(); shake(0.8); cgTry(s => s.game.happytime());
}
function wipeTick(dt) {
  G.wt += dt; const wave = Math.min(GW, Math.floor(GW * G.wt / 1.1));
  for (let x = G.wx; x < wave; x++) for (let y = 0; y < GH; y++) { const i = y * GW + x, m = mat[i]; if (m > 1 && MAT[m].val) kill(i, x, y, x - 3, y + 2, 4, true); }
  for (const c of chunks) for (let k = 0; k < c.n; k++) if (c.m[k] && (c.x + c.lx[k] < wave || G.wt > 1.2)) loose(c, k, c.x - 3, c.y + c.h, 4, true);
  G.wx = wave; if (wave < GW && Math.random() < 0.5) { fx.push({ k: 2, x: wave, y: rnd(GH), r: rnd(6, 12), life: 0.25, max: 0.25, c: '255,210,90' }); SND.boom(rnd(5, 10)); }
  if (G.wt > 1.3 && G.wx >= GW) G.wx = 0;                          // sweep again for anything that landed late
  if (G.wt > 2.4) finishWipe();
}
function finishWipe() {                       // pay the bonus, then the same target comes back one level tougher and richer
  const k = S.scene;
  G.left = 0; G.bonus = Math.round(G.value * G.mult * 0.25); S.cash += G.bonus; S.earned += G.bonus;
  if (!S.best[k] || G.time < S.best[k]) S.best[k] = Math.round(G.time * 10) / 10;
  if (BOT) G.log.push('wipe ' + SCENES[k].name + ' L' + (S.lvl[k] + 1) + ' in ' + Math.round(G.time) + 's +' + fmt(G.sceneCash + G.bonus) + ' @' + mmss(G.simT) + ' pow' + S.up.power + ' cash' + S.up.cash);
  S.lvl[k]++; S.wipes++; if (BOT) botShop();
  const bonus = G.bonus; startScene(S.scene); G.bonus = bonus;
  float(GW / 2, GH * 0.46, '+$' + fmt(bonus) + ' WIPE BONUS', '#ffd400', 1.5);
  if (adsOn() && !BOT) { $('btnDouble').hidden = false; $('dblAmt').textContent = '+$' + fmt(bonus); clearTimeout(G.dblT); G.dblT = setTimeout(() => { $('btnDouble').hidden = true; }, 9000); }
}
function openPanel() {
  if (G.state !== 'play') return;
  G.state = 'panel'; aim.down = false; $('panel').hidden = false; refreshPanel();
}
function closePanel() { if (G.state !== 'panel') return; $('panel').hidden = true; G.state = 'play'; }
function go(k) { if (CG.busy) return; if (k === S.scene) { closePanel(); return; } cgBreak(() => startScene(k)); }
function refreshPanel() {
  if ($('panel').hidden) return;
  $('pCash').textContent = '$' + fmt(S.cash);
  $('targets').innerHTML = SCENES.map((s, k) => {
    const open = S.open[k], can = !open && S.cash >= s.price, cur = open && k === S.scene, lv = S.lvl[k];
    return '<button type="button" class="cardb ' + (cur ? 'cur' : open ? 'open' : can ? 'can' : '') + '" data-k="' + k + '"><span class="nm">' + s.name + '</span><span class="ef">' + s.tip + '<br><b>x' + fmt(s.mult * (1 + LVL_V * lv)) + ' cash</b>' + (open ? ' · Lv ' + (lv + 1) + (twistFor(k, lv) ? ' · ' + twistFor(k, lv).name.toLowerCase() : '') : '') + (S.best[k] ? ' · best ' + mmss(S.best[k]) : '') + '</span><span class="cost">' + (cur ? 'SMASHING NOW' : open ? 'SMASH IT' : '$' + fmt(s.price)) + '</span></button>';
  }).join('');
  $('ups').innerHTML = UPS.map(u => {
    const l = S.up[u.id], max = l >= u.max, c = costOf(u), can = !max && S.cash >= c;
    return '<button type="button" class="cardb ' + (max ? 'max' : can ? 'can' : '') + '" data-u="' + u.id + '"><span class="nm">' + u.name + '</span><span class="ef">' + u.ef(l) + (max ? '' : ' &rarr; ' + u.ef(l + 1).replace(/^[^<]*/, '')) + '</span><span class="cost">' + (max ? 'MAXED' : '$' + fmt(c)) + '</span></button>';
  }).join('');
}
$('targets').addEventListener('click', e => {
  const b = e.target.closest('[data-k]'); if (!b) return; const k = +b.dataset.k, sc = SCENES[k];
  if (S.open[k]) { SND.click(); go(k); return; }
  if (S.cash < sc.price) { SND.nope(); toast('Need $' + fmt(sc.price - S.cash) + ' more'); return; }
  S.cash -= sc.price; S.open[k] = 1; persist(); SND.unlock(); refreshPanel(); toast(sc.name + ' unlocked. Tap it to go there.');
});
$('ups').addEventListener('click', e => {
  const b = e.target.closest('[data-u]'); if (!b) return; const u = UPS.find(q => q.id === b.dataset.u), c = costOf(u);
  if (S.up[u.id] >= u.max) return;
  if (S.cash < c) { SND.nope(); toast('Need $' + fmt(c - S.cash) + ' more'); return; }
  S.cash -= c; S.up[u.id]++; calcStats(); persist(); SND.buy(); refreshPanel();
});
$('btnGo').addEventListener('click', () => { SND.click(); closePanel(); });
$('btnDouble').addEventListener('click', () => cgReward(() => { S.cash += G.bonus; S.earned += G.bonus; $('btnDouble').hidden = true; persist(); SND.unlock(); toast('Bonus doubled: +$' + fmt(G.bonus)); }));
$('btnShop').addEventListener('click', () => { SND.click(); openPanel(); });
$('btnMute').addEventListener('click', () => { audioInit(); setMuted(!S.muted); });
$('btnNuke').addEventListener('click', () => { audioInit(); launchNuke(); });
$('btnStart').addEventListener('click', startGame);
$('word').addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); $('word').blur(); startGame(); } e.stopPropagation(); });
['MONDAY', 'HOMEWORK', 'TRAFFIC', 'EXAMS', 'BILLS', 'SPAM', 'LAG', 'DEADLINE'].forEach(w => { const b = document.createElement('button'); b.type = 'button'; b.textContent = w; b.addEventListener('click', () => { $('word').value = w; SND.click(); }); $('chips').appendChild(b); });

/* weapon bar */
function selectWeapon(id) {
  const w = WMAP[id]; if (!w || G.state === 'title') return;
  if (owns(id)) { if (S.cur !== id) { S.cur = id; SND.click(); uiNow(); } return; }
  if (S.cash < w.price) { SND.nope(); toast(w.name + ': need $' + fmt(w.price - S.cash) + ' more'); return; }
  S.cash -= w.price; S.own[id] = 1; S.cur = id; persist(); SND.unlock(); toast(w.name + ' unlocked'); uiNow();
  const b = $('weps').querySelector('[data-w="' + id + '"]'); b.classList.remove('pop'); void b.offsetWidth; b.classList.add('pop');
}
WEAPONS.forEach((w, k) => {
  const b = document.createElement('button'); b.type = 'button'; b.className = 'wep'; b.dataset.w = w.id; b.setAttribute('aria-label', w.name);
  b.innerHTML = '<span class="k">' + ((k + 1) % 10) + '</span><svg viewBox="0 0 24 24" aria-hidden="true"><path d="' + w.ic + '"/></svg><span class="nm"></span><i class="cd"></i>';
  b.addEventListener('click', () => { audioInit(); selectWeapon(w.id); }); $('weps').appendChild(b); w.el = b; w.nm = b.querySelector('.nm'); w.cdEl = b.querySelector('.cd');
});
function cycle(d) { const own = WEAPONS.filter(w => owns(w.id)), i = own.findIndex(w => w.id === S.cur); selectWeapon(own[(i + d + own.length) % own.length].id); }
let lastCash = -1;
function uiNow() {
  if (S.cash !== lastCash) { lastCash = S.cash; $('cash').textContent = '$' + fmt(S.cash); }
  const p = clamp(1 - G.left / G.total, 0, 1), done = Math.min(100, Math.round(p / 0.9 * 100)), lv = S.lvl[S.scene];
  $('sName').textContent = SCENES[S.scene].name + (lv ? ' Lv ' + (lv + 1) : '') + (G.twist ? ' · ' + G.twist.name : ''); $('pPct').textContent = done + '%'; $('pBar').style.width = done + '%';
  $('rageFill').style.width = (G.rage * 100).toFixed(1) + '%'; $('rageTxt').textContent = G.rage >= 1 ? 'RAGE MAXED: FIRE THE NUKE' : 'RAGE  x' + (1 + G.rage).toFixed(1) + ' cash';
  const nb_ = $('btnNuke'); nb_.classList.toggle('ready', G.rage >= 1); nb_.textContent = G.rage >= 1 ? (COARSE ? 'NUKE!' : 'NUKE! [SPACE]') : 'NUKE ' + Math.floor(G.rage * 100) + '%';
  for (const w of WEAPONS) {
    const own = owns(w.id), tr = G.trial === w.id; w.el.className = 'wep' + (own ? (S.cur === w.id ? ' sel' : '') + (tr ? ' trial' : '') : ' lock' + (S.cash >= w.price ? ' can' : '')) + (w.el.classList.contains('pop') ? ' pop' : '');
    const t = tr ? 'FREE TRY' : own ? w.name : '$' + fmt(w.price); if (w.nm.textContent !== t) w.nm.textContent = t;
    w.cdEl.style.width = own && w.cd > 0.4 && cool[w.id] > 0 ? Math.min(100, cool[w.id] / w.cd * 100) + '%' : '0';
  }
  const newTarget = SCENES.findIndex((sc, k) => !S.open[k] && S.cash >= sc.price), dot = newTarget >= 0 || UPS.some(u => S.up[u.id] < u.max && S.cash >= costOf(u));
  $('shopDot').hidden = !dot;
  if (newTarget >= 0 && G.toldTarget !== newTarget && G.state === 'play') { G.toldTarget = newTarget; toast('New target in the SHOP: ' + SCENES[newTarget].name); SND.ready(); }
  else if (dot && !G.toldShop && G.state === 'play') { G.toldShop = true; toast('Upgrades are waiting in the SHOP'); }
}

/* ======================= input ======================= */
function setAim(e) { aim.x = (e.clientX - ox) / cs; aim.y = (e.clientY - oy) / cs; aim.seen = true; aim.touch = e.pointerType !== 'mouse'; }
cv.addEventListener('pointerdown', e => {
  audioInit(); if (G.state !== 'play' || (e.pointerType === 'mouse' && e.button !== 0)) return;
  e.preventDefault(); setAim(e); aim.lx = aim.x; aim.ly = aim.y; aim.down = true; aim.id = e.pointerId; try { cv.setPointerCapture(e.pointerId); } catch (err) { /* older browsers */ }
});
cv.addEventListener('pointermove', e => { if (aim.down && e.pointerId !== aim.id) return; setAim(e); });
const release = e => { if (e.pointerId === aim.id) aim.down = false; };
cv.addEventListener('pointerup', release); cv.addEventListener('pointercancel', release);
cv.addEventListener('contextmenu', e => e.preventDefault());
cv.addEventListener('wheel', e => { if (G.state === 'play') { e.preventDefault(); cycle(e.deltaY > 0 ? 1 : -1); } }, { passive: false });
window.addEventListener('blur', () => { aim.down = false; });
window.addEventListener('keydown', e => {
  if (e.ctrlKey || e.metaKey || e.altKey || CG.busy || CG.ad) return;
  if (G.state === 'title') { if (e.code === 'Enter') startGame(); return; }
  if (e.code === 'Escape' || e.code === 'KeyP' || e.code === 'Tab') { e.preventDefault(); if (G.state === 'panel') closePanel(); else openPanel(); return; }
  if (e.code === 'KeyM') { setMuted(!S.muted); return; }
  if (G.state !== 'play') return;
  if (e.code === 'Space') { e.preventDefault(); if (!e.repeat) launchNuke(); return; }
  if (e.code === 'KeyQ') cycle(-1); else if (e.code === 'KeyE') cycle(1);
  else if (/^(Digit|Numpad)\d$/.test(e.code)) { const d = +e.code.slice(-1); selectWeapon(WEAPONS[(d + 9) % 10].id); }
});
document.addEventListener('visibilitychange', () => { if (document.hidden) { aim.down = false; persist(); } });
window.addEventListener('resize', () => { resize(); if (G.state === 'title' && GW) build(); });

/* ======================= update ======================= */
function update(dt) {
  if (G.state === 'panel') return;
  if (G.slow > 0) { G.slow -= dt; dt *= 0.4; }
  G.simT += dt;
  if (G.state === 'play') { G.time += dt; weaponTick(dt); } else { G.beam = null; G.flameOn = G.laserOn = false; }
  if (G.state === 'wipe') wipeTick(dt); if (G.state === 'panel') return;
  shotsTick(dt);
  G.fireT += dt; if (G.fireT > 0.08) { G.fireT = 0; fireTick(); }
  G.settleT += dt; if (dirty && G.settleT > 0.04) { G.settleT = 0; settle(); }
  for (let k = chunks.length - 1; k >= 0; k--) if (!stepChunk(chunks[k], dt)) { chunks[k] = chunks[chunks.length - 1]; chunks.pop(); }
  const g = G.space ? 0 : G.grav;
  for (let k = parts.length - 1; k >= 0; k--) {
    const p = parts[k]; p.life -= dt;
    if (p.life <= 0 || p.y > GH + 6) { parts[k] = parts[parts.length - 1]; parts.pop(); continue; }
    if (p.t === 0) {
      p.vy += g * dt; const nx = p.x + p.vx * dt, ny = p.y + p.vy * dt;
      if (ny >= 0 && ny < GH && nx >= 0 && nx < GW && mat[(ny | 0) * GW + (nx | 0)]) { if (Math.abs(p.vy) > 14) { p.vy *= -0.3; p.vx *= 0.6; } else { p.vx = 0; p.vy = 0; p.life = Math.min(p.life, 0.45); } }
      else { p.x = nx; p.y = ny; }
    } else if (p.t === 1) { p.vy += g * 0.5 * dt; p.x += p.vx * dt; p.y += p.vy * dt; }
    else if (p.t === 2) { p.x += p.vx * dt; p.y += p.vy * dt; p.vx *= 1 - dt; p.s += dt * 1.8; }
    else if (p.t === 3) { p.x += p.vx * dt; p.y += p.vy * dt; p.vy -= 22 * dt; p.vx *= 1 - 2 * dt; }
    else { const dx = p.h.x - p.x, dy = p.h.y - p.y, d = Math.hypot(dx, dy) || 1; p.vx += (dx / d * 260 - dy / d * 70) * dt; p.vy += (dy / d * 260 + dx / d * 70) * dt; p.vx *= 0.95; p.vy *= 0.95; p.x += p.vx * dt; p.y += p.vy * dt; if (d < 1.7 || p.h.t >= p.h.d) p.life = 0; }
  }
  G.pr = parts.length > MAXP * 0.8 ? 0.12 : parts.length > MAXP * 0.5 ? 0.3 : 0.55;
  for (let k = fx.length - 1; k >= 0; k--) { fx[k].life -= dt; if (fx[k].life <= 0) fx.splice(k, 1); }
  for (let k = floats.length - 1; k >= 0; k--) { const f = floats[k]; f.life -= dt * 0.9; f.y -= 9 * dt; if (f.life <= 0) floats.splice(k, 1); }
  if (G.banner) { G.banner.t += dt; if (G.banner.t > G.banner.dur) G.banner = null; }
  for (const c of G.clouds) { c.x += c.v * dt; if (c.x > GW + 4) c.x = -c.w - 4; }
  for (const d of G.drops) { if (G.mood === 'storm') { d.y += d.v * dt; d.x -= d.v * 0.25 * dt; } else { d.y += d.v * dt; d.x += Math.sin(G.simT * 1.3 + d.ph) * 4 * dt; } if (d.y > GH) { d.y = -2; d.x = rnd(GW + 20); } if (d.x < -2) d.x += GW + 4; }
  if (G.glints.length && Math.random() < dt * 14) { const i = pick(G.glints); if (mat[i] === GOLD) sparks(i % GW + 0.5, ((i / GW) | 0) + 0.5, 2, '#fff6c0', 10); }
  if (G.mood === 'storm' && Math.random() < dt * 0.12) { G.flash = Math.max(G.flash, 0.22); SND.rumble(); }
  if (G.state === 'play' && G.twist && G.twist.id === 'meteors' && (G.metT -= dt) <= 0) {
    G.metT = rnd(0.9, 1.7); for (let q = 0; q < 60; q++) { const i = Math.floor(Math.random() * N); if (mat[i] > 2 && MAT[mat[i]].val) { FIRE.meteor(i % GW, (i / GW) | 0); break; } }
  }
  for (const s of G.smokers) if (mat[s.i] && Math.random() < 0.2) P(2, s.x, s.y, rnd(1, 5), rnd(-13, -7), rnd(1.6, 3.2), rnd(2, 3.6), '#5c584e');
  // rage, payouts, callouts
  const was = G.rage >= 1; G.idle += dt; if (G.idle > 2.5 && G.rage < 1) G.rage = Math.max(0, G.rage - 0.03 * dt);
  if (G.rage >= 1 && !G.told) { G.told = true; SND.ready(); banner('NUKE READY', '#ff3b30', 1.2); } else if (G.rage < 1) G.told = false;
  G.pendT += dt; if (G.pendT > 0.28 && G.pn) { float(G.pxs / G.pn, G.pys / G.pn - 2, '+$' + fmt(G.pend), G.twist && G.twist.id === 'jackpot' ? '#ffd400' : '#7dffa0', clamp(0.75 + Math.log10(G.pend / G.mult + 1) * 0.22, 0.8, 1.9)); G.pend = 0; G.pn = 0; G.pxs = G.pys = 0; G.pendT = 0; }
  G.burstAcc += G.burst; G.burst = 0; G.burstT += dt;
  if (G.burstT > 0.75) { const n = G.burstAcc; if (G.state === 'play' && !G.banner) { if (n > 4500) banner('OBLITERATED!', '#ff3b30'); else if (n > 1900) banner('DEVASTATING!', '#ff8a00'); else if (n > 800) banner('KABOOM!'); else if (n > 320) banner('NICE!', '#fff', 0.9); } G.burstAcc = 0; G.burstT = 0; }
  const sn = G.snd, tot = sn[0] + sn[1] + sn[2] + sn[3]; if (tot) { SND.crumble(tot); if (sn[3]) SND.glass(); if (sn[2] > 2) SND.metal(); sn[0] = sn[1] = sn[2] = sn[3] = 0; }
  G.shake = Math.max(0, G.shake - dt * 2.4); G.flash = Math.max(0, G.flash - dt * 2.6); G.kick = Math.max(0, G.kick - dt * 6);
  if (G.state === 'play' && G.left <= G.total * 0.1) startWipe();
}

/* ======================= draw ======================= */
let vig = null;
function vignette() {
  vig = document.createElement('canvas'); vig.width = 256; vig.height = 144; const v = vig.getContext('2d'), g = v.createRadialGradient(128, 72, 50, 128, 72, 150);
  g.addColorStop(0, 'rgba(255,40,20,0)'); g.addColorStop(1, 'rgba(255,40,20,1)'); v.fillStyle = g; v.fillRect(0, 0, 256, 144);
}
function draw() {
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.globalAlpha = 1; ctx.globalCompositeOperation = 'source-over';
  ctx.fillStyle = G.sky[1]; ctx.fillRect(0, 0, cw, playH); if (oy > 0.5) { ctx.fillStyle = G.sky[0]; ctx.fillRect(0, 0, cw, oy + 1); }
  const sh = G.shake * cs * 2.2, sx = (Math.random() - 0.5) * sh, sy = (Math.random() - 0.5) * sh + G.kick * cs * 0.4, W = GW * cs, H = GH * cs;
  const X = x => ox + sx + x * cs, Y = y => oy + sy + y * cs;
  ctx.imageSmoothingEnabled = false;
  ctx.drawImage(bgcv, ox + sx * 0.5, oy + sy * 0.5, W, H);
  for (const c of G.clouds) { ctx.fillStyle = 'rgba(' + c.c + ',.5)'; ctx.fillRect(ox + c.x * cs, oy + c.y * cs, c.w * cs, 3 * cs); ctx.fillRect(ox + (c.x + c.w * 0.2) * cs, oy + (c.y - 2) * cs, c.w * 0.5 * cs, 2 * cs); }
  if (pxDirty) { gctx.putImageData(img, 0, 0); pxDirty = false; }
  ctx.drawImage(gcv, ox + sx, oy + sy, W, H);
  for (const c of chunks) {
    const fx_ = G.space ? c.fx : 0;
    if (c.cv) ctx.drawImage(c.cv, X(c.x + fx_), Y(c.y + c.fy), c.w * cs, c.h * cs);
    else for (let k = 0; k < c.n; k++) if (c.m[k]) { ctx.fillStyle = css(c.c[k]); ctx.fillRect(X(c.x + c.lx[k] + fx_), Y(c.y + c.ly[k] + c.fy), cs + 0.5, cs + 0.5); }
  }
  if (G.mood) { ctx.globalCompositeOperation = 'multiply'; ctx.fillStyle = MOOD_TINT[G.mood]; ctx.fillRect(0, 0, cw, playH); ctx.globalCompositeOperation = 'source-over'; }
  if (G.drops.length) {
    if (G.mood === 'storm') { ctx.strokeStyle = 'rgba(190,210,255,.45)'; ctx.lineWidth = Math.max(1, cs * 0.35); ctx.beginPath(); for (const d of G.drops) { ctx.moveTo(X(d.x), Y(d.y)); ctx.lineTo(X(d.x + 0.9), Y(d.y - 3.6)); } ctx.stroke(); }
    else { ctx.fillStyle = 'rgba(255,255,255,.85)'; const s = Math.max(2, cs * 0.7); for (const d of G.drops) ctx.fillRect(X(d.x), Y(d.y), s, s); }
  }
  // debris and smoke
  for (const p of parts) {
    if (p.t === 0 || p.t === 5) { ctx.globalAlpha = p.life < 0.3 ? p.life / 0.3 : 1; ctx.fillStyle = css(p.c); const s = p.s * cs; ctx.fillRect(X(p.x) - s / 2, Y(p.y) - s / 2, s, s); }
    else if (p.t === 2) { ctx.globalAlpha = 0.5 * p.life / p.max; ctx.fillStyle = p.c; const s = p.s * cs; ctx.fillRect(X(p.x) - s / 2, Y(p.y) - s / 2, s, s); }
  }
  ctx.globalAlpha = 1;
  // bombs, rockets, meteors, the nuke
  for (const s of shots) {
    if (s.k === 'bomb') { const r = cs * 1.7; ctx.fillStyle = '#16161c'; ctx.fillRect(X(s.x) - r, Y(s.y) - r, r * 2, r * 2); if (Math.sin(s.t * (30 - s.t * 18)) > 0) { ctx.fillStyle = '#ff3b30'; ctx.fillRect(X(s.x) - cs * 0.6, Y(s.y) - cs * 0.6, cs * 1.2, cs * 1.2); } }
    else if (s.cx !== undefined) {
      ctx.save(); ctx.translate(X(s.cx), Y(s.cy)); ctx.rotate(Math.atan2(s.ty - s.y, s.tx - s.x));
      if (s.k === 'rocket') { ctx.fillStyle = '#e8e8e2'; ctx.fillRect(-cs * 2, -cs * 0.6, cs * 3, cs * 1.2); ctx.fillStyle = '#ff3b30'; ctx.fillRect(cs, -cs * 0.6, cs, cs * 1.2); ctx.fillStyle = '#ffd34d'; ctx.fillRect(-cs * 3.4, -cs * 0.4, cs * 1.4, cs * 0.8); }
      else if (s.k === 'meteor') { ctx.fillStyle = '#ff9b2f'; ctx.fillRect(-cs * 4.5, -cs * 3, cs * 7, cs * 6); ctx.fillStyle = '#5a4034'; ctx.fillRect(-cs * 2.5, -cs * 2.5, cs * 5, cs * 5); ctx.fillStyle = '#3c2a22'; ctx.fillRect(-cs, -cs, cs * 2, cs * 2); }
      else { ctx.fillStyle = '#2f3b2f'; ctx.fillRect(-cs * 5, -cs * 1.6, cs * 7, cs * 3.2); ctx.fillStyle = '#ffd400'; ctx.fillRect(-cs * 2, -cs * 1.6, cs * 1.2, cs * 3.2); ctx.fillStyle = '#ff3b30'; ctx.fillRect(cs * 2, -cs * 1.6, cs * 1.4, cs * 3.2); ctx.fillStyle = '#1c241c'; ctx.fillRect(-cs * 6.4, -cs * 2.6, cs * 1.6, cs * 5.2); }
      ctx.restore();
    }
  }
  for (const h of holes) {
    const r = (2.5 + Math.min(1, h.t) * 2.5 + Math.sin(h.t * 20) * 0.3) * cs, x = X(h.x), y = Y(h.y);
    ctx.strokeStyle = 'rgba(190,120,255,.8)'; ctx.lineWidth = cs * 0.8; for (let q = 0; q < 3; q++) { ctx.beginPath(); ctx.arc(x, y, r * (1.5 + q * 0.9), h.t * (6 - q) + q * 2, h.t * (6 - q) + q * 2 + 2.2); ctx.stroke(); }
    ctx.fillStyle = '#000'; ctx.beginPath(); ctx.arc(x, y, r, 0, TAU); ctx.fill();
  }
  // everything that glows
  ctx.globalCompositeOperation = 'lighter';
  for (let k = 0; k < nb; k++) if (Math.random() < 0.55) { const i = bl[k]; ctx.fillStyle = Math.random() < 0.5 ? 'rgba(255,140,40,.75)' : 'rgba(255,214,90,.6)'; ctx.fillRect(X(i % GW) - cs * 0.3, Y((i / GW) | 0) - cs * 0.9, cs * 1.6, cs * 1.9); }
  for (const p of parts) {
    if (p.t === 1) { ctx.globalAlpha = Math.min(1, p.life / p.max * 1.5); ctx.fillStyle = p.c; const s = p.s * cs; ctx.fillRect(X(p.x) - s / 2, Y(p.y) - s / 2, s, s); }
    else if (p.t === 3) { const u = p.life / p.max; ctx.globalAlpha = Math.min(1, u * 1.4); ctx.fillStyle = p.c; const s = p.s * cs * (0.4 + u * 0.6); ctx.fillRect(X(p.x) - s / 2, Y(p.y) - s / 2, s, s); }
  }
  for (const f of fx) {
    const a = f.life / f.max;
    if (f.k === 0) { ctx.globalAlpha = a * 0.8; ctx.strokeStyle = 'rgb(' + (f.c || '255,255,255') + ')'; ctx.lineWidth = Math.max(1, cs * 2 * a); ctx.beginPath(); ctx.arc(X(f.x), Y(f.y), f.r * cs * (1 - a * a), 0, TAU); ctx.stroke(); }
    else if (f.k === 1) { ctx.globalAlpha = a; ctx.strokeStyle = f.c; ctx.lineWidth = Math.max(1, f.w * cs * 0.3); ctx.beginPath(); ctx.moveTo(X(f.x0), Y(f.y0)); ctx.lineTo(X(f.x1), Y(f.y1)); ctx.stroke(); }
    else if (f.k === 2) { ctx.globalAlpha = a; const r = f.r * cs * (1.2 - a * 0.4), g = ctx.createRadialGradient(X(f.x), Y(f.y), 0, X(f.x), Y(f.y), r); g.addColorStop(0, 'rgba(255,255,255,1)'); g.addColorStop(0.3, 'rgba(' + f.c + ',.8)'); g.addColorStop(1, 'rgba(' + f.c + ',0)'); ctx.fillStyle = g; ctx.fillRect(X(f.x) - r, Y(f.y) - r, r * 2, r * 2); }
    else { ctx.globalAlpha = a; ctx.lineJoin = 'miter'; for (const [c, w] of [['#5aa0ff', f.w * 2.4], ['#ffffff', f.w]]) { ctx.strokeStyle = c; ctx.lineWidth = Math.max(1, w * cs * 0.4); ctx.beginPath(); f.pts.forEach((p, k) => k ? ctx.lineTo(X(p[0]), Y(p[1])) : ctx.moveTo(X(p[0]), Y(p[1]))); ctx.stroke(); } }
  }
  ctx.globalAlpha = 1;
  if (G.beam) { const m = muzzle(), bx = X(G.beam[0]), by = Y(G.beam[1]); for (const [c, w] of [['rgba(255,40,80,.55)', 3.2], ['rgba(255,150,170,.9)', 1.5], ['#fff', 0.6]]) { ctx.strokeStyle = c; ctx.lineWidth = w * cs * (0.9 + Math.random() * 0.2); ctx.beginPath(); ctx.moveTo(X(m[0]), Y(m[1])); ctx.lineTo(bx, by); ctx.stroke(); } const r = cs * 5, g = ctx.createRadialGradient(bx, by, 0, bx, by, r); g.addColorStop(0, '#fff'); g.addColorStop(0.4, 'rgba(255,80,110,.7)'); g.addColorStop(1, 'rgba(255,40,80,0)'); ctx.fillStyle = g; ctx.fillRect(bx - r, by - r, r * 2, r * 2); }
  for (const s of shots) if (s.k === 'meteor' && s.cx !== undefined) { const r = cs * 11, x = X(s.cx), y = Y(s.cy), g = ctx.createRadialGradient(x, y, 0, x, y, r); g.addColorStop(0, 'rgba(255,220,140,.9)'); g.addColorStop(0.4, 'rgba(255,120,40,.45)'); g.addColorStop(1, 'rgba(255,80,20,0)'); ctx.fillStyle = g; ctx.fillRect(x - r, y - r, r * 2, r * 2); }
  if (nk) { const u = nk.t / 1.4, r = (20 + nk.r * 1.5) * cs, x = X(nk.x), y = Y(nk.y), g = ctx.createRadialGradient(x, y, 0, x, y, r); ctx.globalAlpha = Math.max(0, 1 - u); g.addColorStop(0, '#fff'); g.addColorStop(0.35, 'rgba(255,214,120,.9)'); g.addColorStop(0.7, 'rgba(255,90,30,.5)'); g.addColorStop(1, 'rgba(255,60,20,0)'); ctx.fillStyle = g; ctx.fillRect(x - r, y - r, r * 2, r * 2); ctx.globalAlpha = 1; }
  for (const h of holes) { const r = h.R * cs, x = X(h.x), y = Y(h.y), g = ctx.createRadialGradient(x, y, r * 0.1, x, y, r); g.addColorStop(0, 'rgba(160,90,255,.4)'); g.addColorStop(1, 'rgba(120,60,255,0)'); ctx.fillStyle = g; ctx.fillRect(x - r, y - r, r * 2, r * 2); }
  ctx.globalCompositeOperation = 'source-over';
  // crosshair
  if (G.state === 'play' && aim.seen && (!aim.touch || aim.down)) {
    const x = ox + aim.x * cs, y = oy + aim.y * cs, r = cs * (S.cur === 'shotgun' ? 8 : S.cur === 'meteor' ? 12 : S.cur === 'rocket' || S.cur === 'bomb' ? 7 : 3.4), g = r * 0.45;
    for (const [c, w] of [['#000', 5], [aim.down ? '#ffd400' : '#fff', 2]]) { ctx.strokeStyle = c; ctx.lineWidth = w; ctx.beginPath(); ctx.arc(x, y, r, 0, TAU); ctx.moveTo(x - r - g, y); ctx.lineTo(x - r + g, y); ctx.moveTo(x + r - g, y); ctx.lineTo(x + r + g, y); ctx.moveTo(x, y - r - g); ctx.lineTo(x, y - r + g); ctx.moveTo(x, y + r - g); ctx.lineTo(x, y + r + g); ctx.stroke(); }
    ctx.fillStyle = '#fff'; ctx.fillRect(x - 1.5, y - 1.5, 3, 3);
  }
  // floating payouts and the callout
  ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.lineJoin = 'round';
  const fs = clamp(Math.min(cw, playH * 1.6) / 46, 13, 26);
  for (const f of floats) { ctx.globalAlpha = Math.min(1, f.life * 2.2); ctx.font = '400 ' + Math.round(fs * f.s) + 'px "Silkscreen", system-ui, sans-serif'; const x = clamp(X(f.x), 40, cw - 40), y = Math.max(70, Y(f.y)); ctx.lineWidth = 5; ctx.strokeStyle = '#000'; ctx.strokeText(f.text, x, y); ctx.fillStyle = f.c; ctx.fillText(f.text, x, y); }
  ctx.globalAlpha = 1;
  if (G.banner) {
    const b = G.banner, u = b.t / b.dur, sc = u < 0.12 ? 0.5 + u / 0.12 * 0.65 : u < 0.2 ? 1.15 - (u - 0.12) / 0.08 * 0.15 : 1, size = Math.min(cw / (b.text.length * 0.62 + 2), playH * 0.16) * sc;
    ctx.globalAlpha = u > 0.8 ? (1 - u) / 0.2 : 1; ctx.font = '400 ' + Math.round(size) + 'px "Silkscreen", system-ui, sans-serif';
    const x = cw / 2, y = playH * 0.3; ctx.lineWidth = Math.max(6, size * 0.16); ctx.strokeStyle = '#000'; ctx.strokeText(b.text, x, y); ctx.fillStyle = b.c; ctx.fillText(b.text, x, y);
    if (b.sub) { const ss = Math.min(size * 0.5, cw / (b.sub.length * 0.62 + 2)); ctx.font = '400 ' + Math.round(ss) + 'px "Silkscreen", system-ui, sans-serif'; ctx.lineWidth = Math.max(5, ss * 0.2); ctx.strokeText(b.sub, x, y + size * 0.62 + ss * 0.6); ctx.fillStyle = '#ffd400'; ctx.fillText(b.sub, x, y + size * 0.62 + ss * 0.6); }
    ctx.globalAlpha = 1;
  }
  if (G.rage > 0.55 && (G.state === 'play' || G.state === 'wipe')) { if (!vig) vignette(); ctx.imageSmoothingEnabled = true; ctx.globalAlpha = (G.rage - 0.55) * (0.5 + 0.12 * Math.sin(G.simT * 8)); ctx.drawImage(vig, 0, 0, cw, playH); ctx.globalAlpha = 1; }
  if (G.flash > 0) { ctx.fillStyle = 'rgba(255,255,255,' + Math.min(0.85, G.flash) + ')'; ctx.fillRect(0, 0, cw, playH); }
  ctx.fillStyle = G.floor; ctx.fillRect(0, playH, cw, ch - playH);
}

/* ======================= self-play, for testing (#bot) ======================= */
const bot = { t: 0, tx: 0, ty: 0 };
function botShop() {
  for (let pass = 0; pass < 60; pass++) {
    const k = SCENES.findIndex((sc, i) => !S.open[i] && S.cash >= sc.price); if (k >= 0) { S.cash -= SCENES[k].price; S.open[k] = 1; S.scene = k; G.log.push('open ' + SCENES[k].name + ' @' + mmss(G.simT)); continue; }
    const u = UPS.filter(q => S.up[q.id] < q.max && costOf(q) <= S.cash * 0.6).sort((a, b) => costOf(a) - costOf(b))[0]; if (!u) break; S.cash -= costOf(u); S.up[u.id]++;
  }
  calcStats();
}
function botTick() {
  if (G.state === 'title') { startGame(); return; }
  if (G.state !== 'play') return;
  for (const w of WEAPONS) if (!S.own[w.id] && S.cash >= w.price) { S.cash -= w.price; S.own[w.id] = 1; S.cur = w.id; G.log.push('buy ' + w.name + ' @' + mmss(G.simT)); }
  bot.t -= 1 / 60;
  if (bot.t <= 0) {
    bot.t = 0.3; let found = false;
    for (let q = 0; q < 80 && !found; q++) { const i = Math.floor(Math.random() * N); if (MAT[mat[i]].val) { bot.tx = i % GW; bot.ty = (i / GW) | 0; found = true; } }
    if (!found && chunks.length) { const c = pick(chunks); bot.tx = c.x + c.w / 2; bot.ty = c.y + c.h / 2; }
    const own = WEAPONS.filter(w => S.own[w.id]); S.cur = Math.random() < 0.75 ? own[own.length - 1].id : pick(own).id;
  }
  aim.x += (bot.tx - aim.x) * 0.25; aim.y += (bot.ty - aim.y) * 0.25; aim.seen = true; aim.touch = false; aim.down = true;
  if (G.rage >= 1) launchNuke();
}

/* ======================= boot ======================= */
let last = 0, started = false, MANUAL = false;
function tickAudio() {
  if (!AU.ctx) return; const t = AU.ctx.currentTime;
  AU.flame.gain.setTargetAtTime(G.flameOn ? 0.4 : 0, t, 0.04); AU.laser.gain.setTargetAtTime(G.laserOn ? 0.16 : 0, t, 0.03); musicTick();
}
function frame(t) {
  requestAnimationFrame(frame); if (MANUAL) return;
  const dt = Math.min(0.05, (t - last) / 1000 || 0.016); last = t;
  if (BOT) { for (let s = 0; s < BOTN; s++) { botTick(); update(1 / 60); } document.body.dataset.dbg = JSON.stringify({ t: mmss(G.simT), scene: S.scene, lvl: S.lvl, cash: fmt(S.cash), earned: fmt(S.earned), own: Object.keys(S.own).length, up: S.up, left: G.left, total: G.total, chunks: chunks.length, parts: parts.length, log: G.log.slice(-60) }); }
  else update(dt);
  G.uiT += dt; if (G.uiT > 0.1) { G.uiT = 0; uiNow(); if (!$('panel').hidden) $('pCash').textContent = '$' + fmt(S.cash); }
  G.saveT += dt; if (G.saveT > 6) { G.saveT = 0; persist(); }
  if (!BOT || BOTN <= 8 || (G.fr = (G.fr | 0) + 1) % 6 === 0) draw();
  tickAudio(); cgGameplay((G.state === 'play' || G.state === 'wipe') && !CG.ad);
}
function boot() {
  if (started) return; started = true;
  resize(); build(); G.state = 'title'; $('title').hidden = false; $('word').value = S.word;
  if (S.wipes) $('startHint').textContent = 'Welcome back. $' + fmt(S.cash) + ' in the bank.';
  uiNow(); requestAnimationFrame(frame); cgLoad();
}
loadSave(); setMuted(S.muted);
if (TEST) window.__bt = { S, G, aim, FIRE, WEAPONS, SCENES, build, startScene, startGame, launchNuke, openPanel, closePanel, explode, blast, update, draw, uiNow, persist, manual(v) { MANUAL = v; }, twistFor, TWISTS, grid: () => ({ GW, GH, gy, mat, hp, px, cs, ox, oy }), counts: () => ({ left: G.left, total: G.total, chunks: chunks.length, parts: parts.length, burning: nb, state: G.state }) };
setTimeout(boot, 1800);
if (document.fonts && document.fonts.load) document.fonts.load('400 24px "Silkscreen"').then(boot, boot); else boot();
})();
