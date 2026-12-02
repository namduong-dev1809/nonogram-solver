// Nonogram solver for make.fun's nonogram-solver-01 bounty. Each puzzle becomes CNF (order encoding: "block j starts
// at or before p"), solved by a small CDCL SAT solver. All ten puzzles share one deterministic work budget, handed out
// in round-robin slices so the easy ones finish first; an unsolved puzzle gets an all-empty grid in the right format.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';

function parse(text) {
  const L = text.trim().split('\n');
  const [w, h] = L[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return { w, h, rows: L.slice(1, 1 + h).map(clue), cols: L.slice(1 + h, 1 + h + w).map(clue) };
}

// CNF for the puzzle, order encoding: Y[j][p] = "block j starts at or before p".
// Returns {nv, cls} with cls a flat Int32Array of [len, lits...] records.
function encode(P) {
  let nv = P.w * P.h;
  const out = [];
  const T = -1, F = -2; // constant true / false
  const clause = (...l) => {
    const c = [];
    for (const x of l) { if (x === T) return; if (x !== F) c.push(x); }
    out.push(c.length, ...c);
  };
  const neg = (x) => (x === T ? F : x === F ? T : x ^ 1);
  const line = (cells, b) => {
    const n = cells.length, k = b.length;
    const lo = [], hi = [], Y = [];
    let a = 0;
    for (let j = 0; j < k; j++) { lo.push(a); a += b[j] + 1; }
    a = n + 1;
    for (let j = k - 1; j >= 0; j--) { a -= b[j] + 1; hi[j] = a; }
    for (let j = 0; j < k; j++) { Y.push([]); for (let p = lo[j]; p < hi[j]; p++) Y[j].push(2 * nv++); }
    const y = (j, p) => (j < 0 ? T : j >= k ? F : p < lo[j] ? F : p >= hi[j] ? T : Y[j][p - lo[j]]);
    for (let j = 0; j < k; j++) {
      for (let p = lo[j]; p < hi[j] - 1; p++) clause(y(j, p) ^ 1, y(j, p + 1));
      if (j + 1 < k) for (let p = lo[j + 1]; p < hi[j + 1]; p++) clause(y(j + 1, p) ^ 1, y(j, p - b[j] - 1));
    }
    for (let i = 0; i < n; i++) {
      const x = 2 * cells[i];
      for (let j = 0; j < k; j++) clause(neg(y(j, i)), y(j, i - b[j]), x);
      for (let j = 0; j <= k; j++) clause(x ^ 1, neg(j ? y(j - 1, i - b[j - 1]) : T), y(j, i));
    }
  };
  for (let y = 0; y < P.h; y++) line(Array.from({ length: P.w }, (_, x) => y * P.w + x), P.rows[y]);
  for (let x = 0; x < P.w; x++) line(Array.from({ length: P.h }, (_, y) => y * P.w + x), P.cols[x]);
  return { nv, cls: Int32Array.from(out) };
}


// Returns a resumable solver: run(n) searches n more conflicts and answers the var values (Uint8Array, 1 true),
// null when unsat, or undefined when the n conflicts ran out.
function sat(nv, cls, decideVars = nv) {
  let mem = new Int32Array(cls.length + 1024), top = 0; // clause ref c: mem[c]=len, mem[c+1]=lbd (0 original, -1 deleted), lits at c+2..
  const W = [];
  for (let i = 0; i < 2 * nv; i++) W.push([]);
  const val = new Int8Array(2 * nv); // per literal: 1 true, -1 false
  const lev = new Int32Array(nv), rsn = new Int32Array(nv).fill(-1), trail = new Int32Array(nv);
  let tn = 0, qh = 0;
  const lim = [];
  const act = new Float64Array(nv), pol = new Uint8Array(nv).fill(1), seen = new Uint8Array(nv);
  let inc = 1;
  // binary max-heap of decision vars by activity
  const heap = new Int32Array(nv), hpos = new Int32Array(nv).fill(-1);
  let hn = 0;
  const up = (i) => { const v = heap[i]; while (i > 0) { const p = (i - 1) >> 1; if (act[heap[p]] >= act[v]) break; heap[i] = heap[p]; hpos[heap[i]] = i; i = p; } heap[i] = v; hpos[v] = i; };
  const down = (i) => { const v = heap[i]; for (;;) { let c = 2 * i + 1; if (c >= hn) break; if (c + 1 < hn && act[heap[c + 1]] > act[heap[c]]) c++; if (act[heap[c]] <= act[v]) break; heap[i] = heap[c]; hpos[heap[i]] = i; i = c; } heap[i] = v; hpos[v] = i; };
  const hins = (v) => { if (hpos[v] < 0 && v < decideVars) { heap[hn] = v; hpos[v] = hn; up(hn++); } };
  const hpop = () => { const v = heap[0]; hpos[v] = -1; if (--hn > 0) { heap[0] = heap[hn]; hpos[heap[0]] = 0; down(0); } return v; };
  const bump = (v) => { if ((act[v] += inc) > 1e100) { for (let i = 0; i < nv; i++) act[i] *= 1e-100; inc *= 1e-100; } if (hpos[v] >= 0) up(hpos[v]); };

  const assign = (l, r) => { val[l] = 1; val[l ^ 1] = -1; const v = l >> 1; lev[v] = lim.length; rsn[v] = r; trail[tn++] = l; };
  const store = (lits, n, lbd) => {
    if (top + n + 2 > mem.length) { const m = new Int32Array(mem.length * 2); m.set(mem); mem = m; }
    const c = top;
    mem[c] = n; mem[c + 1] = lbd;
    for (let k = 0; k < n; k++) mem[c + 2 + k] = lits[k];
    top += n + 2;
    W[lits[0]].push(c); W[lits[1]].push(c); // watch: clause is in W[l] for its 2 first lits l
    return c;
  };

  // load the original clauses
  const units = [];
  for (let p = 0; p < cls.length; p += cls[p] + 1) {
    const n = cls[p];
    if (n === 1) units.push(cls[p + 1]);
    else store(cls.subarray(p + 1, p + 1 + n), n, 0);
  }
  let dead = false;
  for (const u of units) { if (val[u] === -1) dead = true; else if (!val[u]) assign(u, -1); }
  cls = null; // loaded: let the CNF go
  for (let v = 0; v < decideVars; v++) hins(v);

  // watched literals are mem[c+2], mem[c+3]; a clause sits in W[l] when l is watched and is visited when l turns false
  const propagate = () => {
    while (qh < tn) {
      const fl = trail[qh++] ^ 1, ws = W[fl];
      let i = 0, j = 0;
      const n = ws.length;
      work += n + 1;
      next: for (; i < n; i++) {
        const c = ws[i];
        let a = mem[c + 2];
        if (a === fl) { a = mem[c + 3]; mem[c + 2] = a; mem[c + 3] = fl; }
        if (val[a] === 1) { ws[j++] = c; continue; }
        const e = c + 2 + mem[c];
        for (let k = c + 4; k < e; k++) {
          const l = mem[k];
          if (val[l] !== -1) { mem[c + 3] = l; mem[k] = fl; W[l].push(c); continue next; }
        }
        ws[j++] = c;
        if (val[a] === -1) { while (++i < n) ws[j++] = ws[i]; ws.length = j; qh = tn; return c; }
        assign(a, c);
      }
      ws.length = j;
    }
    return -1;
  };

  const backtrack = (L) => {
    if (lim.length <= L) return;
    const to = lim[L];
    for (let k = tn - 1; k >= to; k--) { const l = trail[k], v = l >> 1; val[l] = val[l ^ 1] = 0; pol[v] = l & 1; rsn[v] = -1; hins(v); }
    tn = qh = to; lim.length = L;
  };

  const learnt = [], levSeen = new Int32Array(nv + 1), stk = [];
  let stamp = 0;
  const redundant = (p, abs, clear) => {
    stk.length = 0; stk.push(p);
    const top = clear.length;
    while (stk.length) {
      const r = rsn[stk.pop() >> 1], e = r + 2 + mem[r];
      for (let k = r + 3; k < e; k++) {
        const l = mem[k], v = l >> 1;
        if (seen[v] || !lev[v]) continue;
        if (rsn[v] >= 0 && (abs & (1 << (lev[v] & 31)))) { seen[v] = 1; stk.push(l); clear.push(l); continue; }
        for (let i = top; i < clear.length; i++) seen[clear[i] >> 1] = 0;
        clear.length = top;
        return false;
      }
    }
    return true;
  };
  const analyze = (confl) => {
    learnt.length = 1;
    let path = 0, p = -1, idx = tn - 1;
    const dl = lim.length;
    do {
      if (mem[confl + 1] > 2) { // glucose: a learnt clause used in analysis may get a better LBD
        stamp++; let d = 0; const e = confl + 2 + mem[confl];
        for (let k = confl + 2; k < e; k++) { const L = lev[mem[k] >> 1]; if (levSeen[L] !== stamp) { levSeen[L] = stamp; d++; } }
        if (d + 1 < mem[confl + 1]) mem[confl + 1] = d + 1;
      }
      const s = confl + 2, e = s + mem[confl];
      for (let k = p < 0 ? s : s + 1; k < e; k++) {
        const q = mem[k], v = q >> 1;
        if (!seen[v] && lev[v] > 0) {
          seen[v] = 1; bump(v);
          if (lev[v] >= dl) path++; else learnt.push(q);
        }
      }
      while (!seen[trail[idx--] >> 1]);
      p = trail[idx + 1]; confl = rsn[p >> 1]; seen[p >> 1] = 0; path--;
    } while (path > 0);
    learnt[0] = p ^ 1;
    // recursive minimisation (MiniSat's litRedundant): drop literals implied by the others
    const all = learnt.slice(1);
    let abs = 0;
    for (let i = 1; i < learnt.length; i++) abs |= 1 << (lev[learnt[i] >> 1] & 31);
    let j = 1;
    for (let i = 1; i < learnt.length; i++) if (rsn[learnt[i] >> 1] < 0 || !redundant(learnt[i], abs, all)) learnt[j++] = learnt[i];
    for (const l of all) seen[l >> 1] = 0;
    learnt.length = j;
    // backjump level: highest level among the rest, put that literal second
    let bl = 0, bi = 1;
    for (let i = 1; i < j; i++) { const L = lev[learnt[i] >> 1]; if (L > bl) { bl = L; bi = i; } }
    if (j > 1) { const t = learnt[1]; learnt[1] = learnt[bi]; learnt[bi] = t; }
    stamp++;
    let lbd = 0;
    for (let i = 0; i < j; i++) { const L = lev[learnt[i] >> 1]; if (levSeen[L] !== stamp) { levSeen[L] = stamp; lbd++; } }
    return [bl, lbd];
  };

  const learnts = [];
  const reduce = () => {
    learnts.sort((a, b) => mem[b + 1] - mem[a + 1] || a - b); // worst (high LBD, old) first
    const keep = [], half = learnts.length >> 1;
    for (let i = 0; i < learnts.length; i++) {
      const c = learnts[i], l0 = mem[c + 2];
      const locked = val[l0] === 1 && rsn[l0 >> 1] === c;
      if (i < half && mem[c + 1] > 2 && !locked) mem[c + 1] = -1;
      else keep.push(c);
    }
    // compact the arena: live clauses move down, every reference is forwarded, deleted ones leave the watch lists
    const nm = new Int32Array(mem.length);
    let nt = 0;
    for (let c = 0; c < top;) {
      const len = mem[c];
      if (mem[c + 1] >= 0) { nm.set(mem.subarray(c, c + len + 2), nt); mem[c + 1] = -2 - nt; nt += len + 2; }
      c += len + 2;
    }
    for (const ws of W) {
      let j = 0;
      for (let i = 0; i < ws.length; i++) { const f = mem[ws[i] + 1]; if (f <= -2) ws[j++] = -2 - f; }
      ws.length = j;
    }
    for (let v = 0; v < nv; v++) if (rsn[v] >= 0) rsn[v] = -2 - mem[rsn[v] + 1];
    learnts.length = 0;
    for (const c of keep) learnts.push(-2 - mem[c + 1]);
    mem = nm; top = nt;
  };

  // glucose restarts: restart when the last 50 LBDs average 25% above the global average; block when the trail is long
  const LQ = new Int32Array(50), TQ = new Int32Array(5000);
  let lqn = 0, lqi = 0, lqs = 0, tqn = 0, tqi = 0, tqs = 0, lbdAll = 0;
  let work = 0, conflicts = 0, decisions = 0, nextReduce = 2000, nReduce = 0, decay = 0.8;
  if (dead || propagate() >= 0) dead = true;
  // run(n, wmax): stop after n more conflicts or once the work counter passes wmax
  const run = (n, wmax = Infinity) => {
  if (dead) return null;
  const end = conflicts + n;
  for (;;) {
    const confl = propagate();
    if (confl >= 0) {
      conflicts++;
      if (!lim.length) { dead = true; return null; }
      tqs += tn - (tqn === 5000 ? TQ[tqi] : 0); TQ[tqi] = tn; tqi = (tqi + 1) % 5000; if (tqn < 5000) tqn++;
      if (conflicts > 10000 && lqn === 50 && tn > 1.4 * tqs / tqn) { lqn = lqs = 0; }
      const [bl, lbd] = analyze(confl);
      lqs += lbd - (lqn === 50 ? LQ[lqi] : 0); LQ[lqi] = lbd; lqi = (lqi + 1) % 50; if (lqn < 50) lqn++;
      lbdAll += lbd;
      backtrack(bl);
      if (learnt.length === 1) assign(learnt[0], -1);
      else { const c = store(learnt, learnt.length, lbd); learnts.push(c); assign(learnt[0], c); }
      inc /= decay;
      if (conflicts % 5000 === 0 && decay < 0.95) decay += 0.01;
      if (conflicts >= end || work >= wmax) { return undefined; }
      if (lqn === 50 && lqs / 50 * 0.8 > lbdAll / conflicts) { lqn = lqs = 0; backtrack(0); }
      continue;
    }
    if (conflicts >= nextReduce) { reduce(); nextReduce += 2000 + 300 * ++nReduce; }
    let v = -1;
    while (hn) { const u = hpop(); if (!val[2 * u]) { v = u; break; } }
    if (v < 0) {
     
      const res = new Uint8Array(nv);
      for (let u = 0; u < nv; u++) res[u] = val[2 * u] === 1 ? 1 : 0;
      return res;
    }
    decisions++;
    lim.push(tn);
    assign(2 * v + pol[v], -1);
  }
  };
  return { run, conflicts: () => conflicts, work: () => work };
}


function render(P, g) {
  let s = '';
  for (let y = 0; y < P.h; y++) { for (let x = 0; x < P.w; x++) s += g[y * P.w + x] === 1 ? '#' : '.'; s += '\n'; }
  return s;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BUDGET = 3e8; // total work (watch-list visits) over the set

const jobs = readdirSync(I).sort().map((id) => {
  const P = parse(readFileSync(`${I}/${id}/puzzle.txt`, 'utf8'));
  const { nv, cls } = encode(P);
  return { id, P, s: sat(nv, cls), g: null, done: false };
});
let used = 0;
for (let slice = 1000; used < BUDGET && jobs.some((j) => !j.done); slice *= 2) {
  for (const j of jobs) {
    if (j.done || used >= BUDGET) continue;
    const before = j.s.work();
    const r = j.s.run(slice, before + BUDGET - used);
    used += j.s.work() - before;
    if (r !== undefined) { j.done = true; j.g = r; j.s = null; }
  }
}
for (const j of jobs) {
  const { w, h } = j.P;
  mkdirSync(`${O}/${j.id}`, { recursive: true });
  writeFileSync(`${O}/${j.id}/solution.txt`, j.g ? render(j.P, j.g) : ('.'.repeat(w) + '\n').repeat(h));
}
