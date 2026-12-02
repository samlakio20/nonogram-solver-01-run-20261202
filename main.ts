import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let W = 0;
const WC = 50000;
const lae = (a, b) => a === -Infinity ? b : b === -Infinity ? a : a > b ? a + Math.log1p(Math.exp(b - a)) : b + Math.log1p(Math.exp(a - b));
const cl = v => v < 1e-9 ? 1e-9 : v > 1 - 1e-9 ? 1 - 1e-9 : v;
let fB, bB, w0, w1, s0, s1, FW, BW, rB, rO, cB, cO, eS, fS, cS, mS, Pb;
function al(n) {
  const K = Math.ceil(n / 2) + 1;
  fB = new Uint8Array((K + 1) * (n + 2)); bB = new Uint8Array((K + 1) * (n + 3));
  w0 = new Float64Array(n + 1); w1 = new Float64Array(n + 1); s0 = new Float64Array(n + 1); s1 = new Float64Array(n + 1);
  FW = new Float64Array((K + 1) * (n + 2)); BW = new Float64Array((K + 1) * (n + 3));
  rB = new Int8Array(n); rO = new Int8Array(n); cB = new Int8Array(n); cO = new Int8Array(n);
  eS = new Int32Array(n + 1); fS = new Int32Array(n + 1); cS = new Uint8Array(n); mS = new Int32Array(n + 1);
  Pb = new Float64Array(n + 1);
}
function sl(a, k, o) {
  const L = a.length, n = k.length, em = eS, fl = fS;
  for (let i = 0; i < L; i++) { em[i + 1] = em[i] + (a[i] === 2 ? 1 : 0); fl[i + 1] = fl[i] + (a[i] === 1 ? 1 : 0); }
  const nE = (s, e) => em[e] - em[s] === 0, nF = (s, e) => fl[e] - fl[s] === 0, W1 = L + 1, fw = fB;
  fw.fill(0, 0, (n + 1) * W1);
  for (let i = 0; i <= L; i++) fw[i] = nF(0, i) ? 1 : 0;
  for (let j = 1; j <= n; j++) {
    const l = k[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = fw[j * W1 + i - 1] === 1 && a[i - 1] !== 1;
      const s = i - l;
      if (!ok && s >= 0 && nE(s, i)) ok = j === 1 ? fw[s] === 1 : s >= 1 && a[s - 1] !== 1 && fw[(j - 1) * W1 + s - 1] === 1;
      fw[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fw[n * W1 + L] !== 1) return false;
  const W2 = L + 2, bw = bB;
  bw.fill(0, 0, (n + 1) * W2);
  for (let i = 0; i <= L; i++) bw[n * W2 + i] = nF(i, L) ? 1 : 0;
  for (let j = n - 1; j >= 0; j--) {
    const l = k[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = a[i] !== 1 && bw[j * W2 + i + 1] === 1;
      const e2 = i + l;
      if (!ok && e2 <= L && nE(i, e2)) ok = j === n - 1 ? bw[n * W2 + e2] === 1 : e2 < L && a[e2] !== 1 && bw[(j + 1) * W2 + e2 + 1] === 1;
      bw[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const cE = cS;
  cE.fill(0, 0, L);
  for (let c = 0; c < L; c++) {
    if (a[c] === 1) continue;
    for (let j = 0; j <= n; j++) if (fw[j * W1 + c] === 1 && bw[j * W2 + c + 1] === 1) { cE[c] = 1; break; }
  }
  const mk = mS;
  mk.fill(0, 0, L + 1);
  for (let j = 0; j < n; j++) {
    const l = k[j];
    for (let s = 0; s + l <= L; s++) {
      if (!nE(s, s + l)) continue;
      const lf = j === 0 ? fw[s] === 1 : s >= 1 && a[s - 1] !== 1 && fw[j * W1 + s - 1] === 1;
      if (!lf) continue;
      const e2 = s + l;
      const rt = j === n - 1 ? bw[n * W2 + e2] === 1 : e2 < L && a[e2] !== 1 && bw[(j + 1) * W2 + e2 + 1] === 1;
      if (!rt) continue;
      mk[s]++; mk[e2]--;
    }
  }
  let r = 0;
  for (let c = 0; c < L; c++) {
    r += mk[c];
    const f = r > 0, e2 = cE[c] === 1;
    if (!f && !e2) return false;
    o[c] = f && e2 ? 0 : f ? 1 : 2;
  }
  return true;
}
function lc(v) {
  const o = [];
  let r = 0;
  for (const c of v) { if (c === 1) r++; else if (r > 0) { o.push(r); r = 0; } }
  if (r > 0) o.push(r);
  return o;
}
function vf(p, g) {
  const sm = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const rw = new Int8Array(p.W), co = new Int8Array(p.H);
  for (let y = 0; y < p.H; y++) { for (let x = 0; x < p.W; x++) rw[x] = g[y * p.W + x]; if (!sm(lc(rw), p.rows[y])) return false; }
  for (let x = 0; x < p.W; x++) { for (let y = 0; y < p.H; y++) co[y] = g[y * p.W + x]; if (!sm(lc(co), p.cols[x])) return false; }
  return true;
}
function ls(p, g, dR, dC) {
  const { W: Wd, H, rows, cols } = p;
  const rD = dR ?? new Uint8Array(H).fill(1), cD = dC ?? new Uint8Array(Wd).fill(1);
  for (let m = true; m;) {
    m = false;
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue;
      rD[y] = 0;
      let u = 0;
      for (let x = 0; x < Wd; x++) { rB[x] = g[y * Wd + x]; if (rB[x] === 0) u++; }
      if (u === 0) continue;
      if (++W > WC) return 'stuck';
      if (!sl(rB.subarray(0, Wd), rows[y], rO.subarray(0, Wd))) return 'contradiction';
      for (let x = 0; x < Wd; x++) if (rO[x] !== rB[x]) { g[y * Wd + x] = rO[x]; cD[x] = 1; m = true; }
    }
    for (let x = 0; x < Wd; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let u = 0;
      for (let y = 0; y < H; y++) { cB[y] = g[y * Wd + x]; if (cB[y] === 0) u++; }
      if (u === 0) continue;
      if (++W > WC) return 'stuck';
      if (!sl(cB.subarray(0, H), cols[x], cO.subarray(0, H))) return 'contradiction';
      for (let y = 0; y < H; y++) if (cO[y] !== cB[y]) { g[y * Wd + x] = cO[y]; rD[y] = 1; m = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === 0) return 'stuck';
  return vf(p, g) ? 'solved' : 'contradiction';
}
function lm(L, k, q) {
  const n = k.length;
  for (let t = 0; t < L; t++) { const p = cl(q[t]); w0[t] = Math.log(1 - p); w1[t] = Math.log(p); }
  s0[0] = 0; s1[0] = 0;
  for (let t = 0; t < L; t++) { s0[t + 1] = s0[t] + w0[t]; s1[t + 1] = s1[t] + w1[t]; }
  const W1 = L + 1, fw = FW;
  fw.fill(-Infinity, 0, (n + 1) * W1);
  for (let i = 0; i <= L; i++) fw[i] = s0[i];
  for (let j = 1; j <= n; j++) {
    const l = k[j - 1];
    for (let i = 1; i <= L; i++) {
      const a = fw[j * W1 + i - 1] + w0[i - 1];
      let b = -Infinity;
      const s = i - l;
      if (s >= 0) {
        if (s === 0) { if (j === 1) b = s1[i] - s1[0]; }
        else { const v = fw[(j - 1) * W1 + s - 1]; if (v > -Infinity) b = v + w0[s - 1] + (s1[i] - s1[s]); }
      }
      fw[j * W1 + i] = lae(a, b);
    }
  }
  const Z = fw[n * W1 + L];
  if (Z === -Infinity) return null;
  const W2 = L + 2, bw = BW;
  bw.fill(-Infinity, 0, (n + 1) * W2);
  for (let i = 0; i <= L; i++) bw[n * W2 + i] = s0[L] - s0[i];
  for (let j = n - 1; j >= 0; j--) {
    const l = k[j];
    for (let i = L - 1; i >= 0; i--) {
      const a = w0[i] + bw[j * W2 + i + 1];
      let b = -Infinity;
      const e2 = i + l;
      if (e2 <= L) {
        if (e2 === L) { if (j === n - 1) b = s1[L] - s1[i]; }
        else { const v = bw[(j + 1) * W2 + e2 + 1]; if (v > -Infinity) b = (s1[e2] - s1[i]) + w0[e2] + v; }
      }
      bw[j * W2 + i] = lae(a, b);
    }
  }
  const P = Pb, df = Pb;
  df.fill(0, 0, L + 1);
  for (let j = 0; j < n; j++) {
    const l = k[j];
    for (let s = 0; s + l <= L; s++) {
      const e2 = s + l;
      let lf = -Infinity, rt = -Infinity;
      if (s === 0) { if (j === 0) lf = 0; }
      else { const v = fw[j * W1 + s - 1]; if (v > -Infinity) lf = v + w0[s - 1]; }
      if (e2 === L) { if (j === n - 1) rt = 0; }
      else { const v = bw[(j + 1) * W2 + e2 + 1]; if (v > -Infinity) rt = w0[e2] + v; }
      if (lf === -Infinity || rt === -Infinity) continue;
      const w = Math.exp(lf + (s1[e2] - s1[s]) + rt - Z);
      df[s] += w; df[e2] -= w;
    }
  }
  let ac = 0;
  for (let t = 0; t < L; t++) { ac += df[t]; P[t] = ac; }
  return P;
}
function at(p, a) {
  const { W: Wd, H } = p;
  const g = new Int8Array(Wd * H);
  const R = new Float64Array(Wd * H).fill(0.5), C = new Float64Array(Wd * H).fill(0.5);
  const q = new Float64Array(Math.max(Wd, H));
  const hR = new Uint8Array(H), hC = new Uint8Array(Wd);
  let sd = (1234567 + a * 2654435761) >>> 0;
  const rn = () => (sd = (sd * 1664525 + 1013904223) >>> 0) / 4294967296;
  const tr = [];
  let od = [], oi = 0;
  const bo = () => {
    if (W > WC) return false;
    for (let y = 0; y < H; y++) hR[y] = 0;
    for (let x = 0; x < Wd; x++) hC[x] = 0;
    for (let i = 0; i < g.length; i++) if (g[i] === 0) { hR[(i / Wd) | 0] = 1; hC[i % Wd] = 1; }
    for (let s = 0; s < 12; s++) {
      let mc = 0;
      for (let y = 0; y < H; y++) {
        if (!hR[y]) continue;
        for (let x = 0; x < Wd; x++) q[x] = g[y * Wd + x] === 1 ? 1 : g[y * Wd + x] === 2 ? 0 : C[y * Wd + x];
        const P = lm(Wd, p.rows[y], q);
        if (++W > WC) return false;
        if (!P) return false;
        for (let x = 0; x < Wd; x++) {
          const i = y * Wd + x;
          if (g[i] !== 0) { R[i] = g[i] === 1 ? 1 : 0; continue; }
          const qq = cl(C[i]), pp = P[x], nm = pp / qq, dn = nm + (1 - pp) / (1 - qq), nv = 0.5 * R[i] + 0.5 * (nm / dn);
          if (Math.abs(nv - R[i]) > mc) mc = Math.abs(nv - R[i]);
          R[i] = nv;
        }
      }
      for (let x = 0; x < Wd; x++) {
        if (!hC[x]) continue;
        for (let y = 0; y < H; y++) q[y] = g[y * Wd + x] === 1 ? 1 : g[y * Wd + x] === 2 ? 0 : R[y * Wd + x];
        const P = lm(H, p.cols[x], q);
        if (++W > WC) return false;
        if (!P) return false;
        for (let y = 0; y < H; y++) {
          const i = y * Wd + x;
          if (g[i] !== 0) { C[i] = g[i] === 1 ? 1 : 0; continue; }
          const qq = cl(R[i]), pp = P[y], nm = pp / qq, dn = nm + (1 - pp) / (1 - qq), nv = 0.5 * C[i] + 0.5 * (nm / dn);
          if (Math.abs(nv - C[i]) > mc) mc = Math.abs(nv - C[i]);
          C[i] = nv;
        }
      }
      if (s >= 2 && mc < 2e-3) break;
    }
    const sc = [];
    for (let i = 0; i < g.length; i++) {
      if (g[i] !== 0) continue;
      const r = cl(R[i]), c = cl(C[i]), b = (r * c) / (r * c + (1 - r) * (1 - c));
      sc.push([Math.abs(b - 0.5) + (a === 0 ? 0 : (rn() - 0.5) * 0.16), i, b > 0.5 ? 1 : 2]);
    }
    if (sc.length === 0) return false;
    sc.sort((x, y) => y[0] - x[0]);
    od = sc.slice(0, 150).map(e2 => [e2[1], e2[2]]);
    oi = 0;
    return true;
  };
  const bk = (dR, dC) => {
    oi = 0;
    while (tr.length > 0) {
      const e2 = tr.pop();
      g.set(e2.s);
      if (!e2.f) {
        e2.f = true;
        tr.push(e2);
        g[e2.c] = e2.v === 1 ? 2 : 1;
        dR.fill(0); dC.fill(0);
        dR[(e2.c / Wd) | 0] = 1; dC[e2.c % Wd] = 1;
        return true;
      }
    }
    return false;
  };
  let dR = null, dC = null;
  for (;;) {
    if (W > WC) return null;
    const st = ls(p, g, dR, dC);
    dR = null; dC = null;
    if (st === 'solved') return g;
    if (st === 'contradiction') {
      const bR = new Uint8Array(H), bC = new Uint8Array(Wd);
      if (!bk(bR, bC)) return null;
      dR = bR; dC = bC;
      continue;
    }
    let cl2 = -1, vl = 1;
    for (;;) {
      if (oi >= od.length) { if (!bo()) return null; }
      const [c, v] = od[oi++];
      if (g[c] === 0) { cl2 = c; vl = v; break; }
    }
    tr.push({ c: cl2, s: g.slice(), v: vl, f: false });
    g[cl2] = vl;
    dR = new Uint8Array(H); dC = new Uint8Array(Wd);
    dR[(cl2 / Wd) | 0] = 1; dC[cl2 % Wd] = 1;
  }
}
function sv(p) {
  al(Math.max(p.W, p.H));
  for (let a = 0; a < 2; a++) {
    W = 0;
    const s = at(p, a);
    if (s) return s;
  }
  W = 0;
  const g = new Int8Array(p.W * p.H);
  ls(p, g, null, null);
  for (let i = 0; i < g.length; i++) if (g[i] === 0) g[i] = 2;
  return g;
}
for (const id of readdirSync(I).sort()) {
  const ln = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const [Ww, Hh] = ln[0].split(' ').map(Number);
  const cu = l => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const p = { W: Ww, H: Hh, rows: ln.slice(1, 1 + Hh).map(cu), cols: ln.slice(1 + Hh, 1 + Hh + Ww).map(cu) };
  W = 0;
  const g = sv(p);
  const o = [];
  for (let y = 0; y < p.H; y++) {
    let r = '';
    for (let x = 0; x < p.W; x++) r += g[y * p.W + x] === 1 ? '#' : '.';
    o.push(r);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), o.join('\n') + '\n');
}
