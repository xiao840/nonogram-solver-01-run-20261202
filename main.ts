// Nonogram solver: exact DP line solving to a fixed point, fully probing,
// then depth-first search. Deterministic: budgets count line solves, never
// the clock; fixed branch order, no randomness. Node 22, no dependencies.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- puzzle parsing ----------
function parse(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return { W, H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) };
}

// ---------- one line, solved exactly by forward/backward DP ----------
// Scratch, sized for the longest line in the set, reused across calls.
let SC = null;
function scratch(L, K) {
  if (!SC || SC.L < L || SC.K < K) {
    SC = { L, K, fw: new Uint8Array((K + 1) * (L + 1)), bw: new Uint8Array((K + 1) * (L + 2)), pe: new Int32Array(L + 1), pf: new Int32Array(L + 1), dm: new Int32Array(L + 1), ce: new Uint8Array(L), cf: new Uint8Array(L) };
  }
  return SC;
}
// Writes the cells every placement agrees on into out; false on contradiction.
function solveLine(ln, cl, out) {
  const L = ln.length, k = cl.length, s = scratch(L, k);
  const { fw, bw, pe, pf, dm, ce, cf } = s;
  for (let i = 0; i < L; i++) { pe[i + 1] = pe[i] + (ln[i] === E ? 1 : 0); pf[i + 1] = pf[i] + (ln[i] === F ? 1 : 0); }
  const noE = (a, b) => pe[b] - pe[a] === 0;
  const noF = (a, b) => pf[b] - pf[a] === 0;
  const W1 = L + 1, W2 = L + 2;
  for (let i = 0; i <= L; i++) fw[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = cl[j - 1], b0 = j * W1;
    for (let i = 0; i <= L; i++) {
      let ok = 0;
      if (i > 0 && fw[b0 + i - 1] && ln[i - 1] !== F) ok = 1;
      const st = i - len;
      if (!ok && st >= 0 && noE(st, i)) {
        if (j === 1) ok = fw[st] ? 1 : 0;
        else if (st >= 1 && ln[st - 1] !== F && fw[(j - 1) * W1 + st - 1]) ok = 1;
      }
      fw[b0 + i] = ok;
    }
  }
  if (!fw[k * W1 + L]) return false;
  for (let i = 0; i <= L; i++) bw[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = cl[j], b0 = j * W2;
    for (let i = L; i >= 0; i--) {
      let ok = 0;
      if (i < L && ln[i] !== F && bw[b0 + i + 1]) ok = 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        if (j === k - 1) ok = bw[k * W2 + e] ? 1 : 0;
        else if (e < L && ln[e] !== F && bw[(j + 1) * W2 + e + 1]) ok = 1;
      }
      bw[b0 + i] = ok;
    }
  }
  for (let c = 0; c < L; c++) { ce[c] = 0; cf[c] = 0; }
  for (let c = 0; c < L; c++) {
    for (let j = 0; j <= k; j++) if (fw[j * W1 + c] && bw[j * W2 + c + 1]) { ce[c] = 1; break; }
  }
  for (let c = 0; c <= L; c++) dm[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = cl[j];
    for (let st = 0; st + len <= L; st++) {
      if (!noE(st, st + len)) continue;
      const left = j === 0 ? fw[st] === 1 : st >= 1 && ln[st - 1] !== F && fw[j * W1 + st - 1] === 1;
      if (!left) continue;
      const e = st + len;
      const right = j === k - 1 ? bw[k * W2 + e] === 1 : e < L && ln[e] !== F && bw[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      dm[st]++; dm[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += dm[c];
    if (run > 0) cf[c] = 1;
    if (ln[c] === F) { if (!cf[c]) return false; out[c] = F; }
    else if (ln[c] === E) { if (!ce[c]) return false; out[c] = E; }
    else {
      if (!cf[c] && !ce[c]) return false;
      out[c] = cf[c] && ce[c] ? U : cf[c] ? F : E;
    }
  }
  return true;
}

// ---------- line solving to a fixed point ----------
// Reused row/column buffers; work counts solveLine calls (the budget unit).
const RB = { r: null, ro: null, c: null, co: null };
function buffers(W, H) {
  // Buffers must be exactly W/H long: solveLine reads ln.length, so a reused
  // longer buffer would solve a phantom longer line against a shorter clue.
  if (!RB.r || RB.r.length !== W) { RB.r = new Int8Array(W); RB.ro = new Int8Array(W); }
  if (!RB.c || RB.c.length !== H) { RB.c = new Int8Array(H); RB.co = new Int8Array(H); }
  return RB;
}
function lineSolve(p, g, budget, dR = null, dC = null) {
  const { W, H, rows, cols } = p, b = buffers(W, H);
  const rD = dR ?? new Uint8Array(H).fill(1), cD = dC ?? new Uint8Array(W).fill(1);
  let work = 0;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue;
      rD[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { b.r[x] = g[y * W + x]; if (b.r[x] === U) unk++; }
      if (!unk) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(b.r, rows[y], b.ro)) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) if (b.ro[x] !== b.r[x]) { g[y * W + x] = b.ro[x]; cD[x] = 1; more = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { b.c[y] = g[y * W + x]; if (b.c[y] === U) unk++; }
      if (!unk) continue;
      if (++work > budget) return { status: 'stuck', work };
      if (!solveLine(b.c, cols[x], b.co)) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) if (b.co[y] !== b.c[y]) { g[y * W + x] = b.co[y]; rD[y] = 1; more = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return { status: 'stuck', work };
  return { status: verify(p, g) ? 'solved' : 'contradiction', work };
}
function verify(p, g) {
  const { W, H, rows, cols } = p;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const clueOf = (cells) => { const o = []; let r = 0; for (const c of cells) { if (c === F) r++; else if (r) { o.push(r); r = 0; } } if (r) o.push(r); return o; };
  for (let y = 0; y < H; y++) if (!same(clueOf(g.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) if (!same(clueOf(Array.from({ length: H }, (_, y) => g[y * W + x])), cols[x])) return false;
  return true;
}

// ---------- fully probing: try each unknown cell both ways ----------
// A value that contradicts is ruled out; cells both trials agree on are set.
function trial(p, g, cell, value, budget) {
  const { W, H } = p, gg = g.slice();
  gg[cell] = value;
  const dR = new Uint8Array(H), dC = new Uint8Array(W);
  dR[(cell / W) | 0] = 1; dC[cell % W] = 1;
  const r = lineSolve(p, gg, budget, dR, dC);
  return { grid: gg, status: r.status, work: r.work };
}
function probe(p, g, budget) {
  let work = 0;
  let r = lineSolve(p, g, budget);
  work += r.work;
  if (r.status !== 'stuck' || work > budget) return { status: r.status, work };
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < g.length; cell++) {
      if (g[cell] !== U) continue;
      const a = trial(p, g, cell, F, budget - work);
      work += a.work;
      if (a.status === 'solved') { g.set(a.grid); return { status: 'solved', work }; }
      const b = trial(p, g, cell, E, budget - work);
      work += b.work;
      if (work > budget) return { status: 'stuck', work };
      if (a.status === 'contradiction' && b.status === 'contradiction') return { status: 'contradiction', work };
      if (b.status === 'solved' && a.status === 'contradiction') { g.set(b.grid); return { status: 'solved', work }; }
      let changed = false;
      if (a.status === 'contradiction') { g.set(b.grid); changed = true; }
      else if (b.status === 'contradiction') { g.set(a.grid); changed = true; }
      else {
        for (let i = 0; i < g.length; i++) {
          if (g[i] === U && a.grid[i] !== U && a.grid[i] === b.grid[i]) { g[i] = a.grid[i]; changed = true; }
        }
        if (changed) {
          r = lineSolve(p, g, budget - work);
          work += r.work;
          if (r.status !== 'stuck') return { status: r.status, work };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', work };
}

// ---------- depth-first search over probing ----------
function branchCell(p, g) {
  const { W, H } = p;
  let best = -1, bestN = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (g[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (g[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  return best;
}
function solve(p, budget) {
  let work = 0, out = false;
  const start = new Int8Array(p.W * p.H);
  const r0 = probe(p, start, budget);
  work += r0.work;
  if (r0.status === 'solved') return { grid: start, solved: true, work };
  if (r0.status === 'contradiction' || work > budget) return { grid: start, solved: false, work };
  const fallback = start.slice();
  let found = null;
  const visit = (g) => {
    if (out || found) return;
    const cell = branchCell(p, g);
    if (cell < 0) return;
    for (const v of [F, E]) {
      const gg = g.slice();
      gg[cell] = v;
      const r = probe(p, gg, budget - work);
      work += r.work;
      if (work > budget) { out = true; return; }
      if (r.status === 'solved') { found = gg; return; }
      if (r.status === 'stuck') { visit(gg); if (out || found) return; }
    }
  };
  visit(start);
  return { grid: found ?? fallback, solved: found !== null, work };
}

// ---------- driver: one work budget per puzzle by size ----------
function budgetFor(p) {
  const n = Math.max(p.W, p.H);
  if (n <= 30) return 20000;
  if (n <= 50) return 250000;
  return 15000;
}
function gridText(p, g) {
  const out = [];
  for (let y = 0; y < p.H; y++) {
    let row = '';
    for (let x = 0; x < p.W; x++) row += g[y * p.W + x] === F ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}
for (const id of readdirSync(I).sort()) {
  const p = parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { grid } = solve(p, budgetFor(p));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, grid));
}
