// Nonogram solver: exact line propagation (DP over block placements) + probing
// (both values, with intersection of the two conditional propagations) +
// backtracking DFS. Deterministic: all budgets are work counts, never the clock.
// One run answers all 10 instances in /input/<id>/puzzle.txt, writing
// /output/<id>/solution.txt ('#' filled, '.' empty, one line per row).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- scratch buffers (single-threaded; reused by every line solve) ----------
const MAXN = 80;
const MAXK = 80;
const pref = new Uint8Array((MAXK + 1) * (MAXN + 1));
const suff = new Uint8Array((MAXK + 1) * (MAXN + 1));
const hasFArr = new Uint16Array(MAXN + 1);
const hasEArr = new Uint16Array(MAXN + 1);
const possF = new Uint8Array(MAXN);
const possE = new Uint8Array(MAXN);

// Solve one line exactly.
// clues: block lengths; cells: Int8Array-like, 0 unknown, 1 filled, -1 empty.
// forced[j]: 1 must fill, -1 must empty, 0 no force (written for every j).
// Returns false on contradiction.
function solveLine(clues, cells, n, forced) {
  const k = clues.length;
  const W = n + 1;
  hasFArr[0] = 0;
  hasEArr[0] = 0;
  for (let j = 0; j < n; j++) {
    const c = cells[j];
    hasFArr[j + 1] = hasFArr[j] + (c === 1 ? 1 : 0);
    hasEArr[j + 1] = hasEArr[j] + (c === -1 ? 1 : 0);
  }
  const noE = (a, b) => hasEArr[b] - hasEArr[a] === 0;
  // pref[i][j]: first i blocks placeable within [0, j), tail after last block
  // (inside [0, j)) free of filled cells.
  for (let j = 0; j <= n; j++) pref[j] = hasFArr[j] === 0 ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = clues[i - 1];
    const row = i * W;
    const prev = (i - 1) * W;
    pref[row] = 0;
    for (let j = 1; j <= n; j++) {
      let v = 0;
      if (cells[j - 1] !== 1 && pref[row + j - 1]) v = 1;
      if (v === 0 && j >= b && noE(j - b, j)) {
        const sep = j - b - 1;
        if ((sep < 0 || cells[sep] !== 1) && pref[prev + (sep < 0 ? 0 : sep)]) v = 1;
      }
      pref[row + j] = v;
    }
  }
  if (!pref[k * W + n]) return false;
  // suff[i][j]: blocks i..k-1 placeable within [j, n), head before first block
  // (inside [j, n)) free of filled cells.
  for (let j = 0; j <= n; j++) suff[k * W + j] = hasFArr[n] - hasFArr[j] === 0 ? 1 : 0;
  for (let i = k - 1; i >= 0; i--) {
    const b = clues[i];
    const row = i * W;
    const next = (i + 1) * W;
    suff[row + n] = 0;
    for (let j = n - 1; j >= 0; j--) {
      let v = 0;
      if (cells[j] !== 1 && suff[row + j + 1]) v = 1;
      if (v === 0 && j + b <= n && noE(j, j + b)) {
        const sep = j + b;
        if ((sep >= n || cells[sep] !== 1) && suff[next + (sep >= n ? n : sep + 1)]) v = 1;
      }
      suff[row + j] = v;
    }
  }
  for (let j = 0; j < n; j++) {
    possF[j] = 0;
    possE[j] = 0;
  }
  // Possibly filled: some block covers j in some consistent placement.
  for (let i = 0; i < k; i++) {
    const b = clues[i];
    const prow = i * W;
    const srow = (i + 1) * W;
    for (let t = 0; t + b <= n; t++) {
      if (!noE(t, t + b)) continue;
      if (t === 0) {
        if (i !== 0) continue; // earlier blocks need room before t
      } else if (cells[t - 1] === 1 || !pref[prow + t - 1]) continue;
      const sep = t + b;
      if (sep >= n) {
        if (i + 1 !== k) continue; // later blocks need room after t
      } else if (cells[sep] === 1 || !suff[srow + sep + 1]) continue;
      for (let j = t; j < t + b; j++) possF[j] = 1;
    }
  }
  // Possibly empty: i blocks before j, rest after j.
  for (let j = 0; j < n; j++) {
    if (cells[j] !== 0) continue;
    for (let i = 0; i <= k; i++) {
      if (pref[i * W + j] && suff[i * W + j + 1]) {
        possE[j] = 1;
        break;
      }
    }
  }
  for (let j = 0; j < n; j++) {
    if (cells[j] !== 0) {
      forced[j] = 0;
      continue;
    }
    if (possF[j] && possE[j]) forced[j] = 0;
    else if (possF[j]) forced[j] = 1;
    else if (possE[j]) forced[j] = -1;
    else return false; // neither possible: contradiction
  }
  return true;
}

// ---------- puzzle solver ----------
class Solver {
  constructor(W, H, rowClues, colClues, grid) {
    this.W = W;
    this.H = H;
    this.rowClues = rowClues;
    this.colClues = colClues;
    this.g = grid ?? new Int8Array(W * H);
    this.q = [];
    this.qHead = 0;
    this.inQ = new Uint8Array(H + W);
    this.bad = false;
    this.forced = new Int8Array(Math.max(W, H));
    this.colBuf = new Int8Array(H);
  }
  clone() {
    const s = new Solver(this.W, this.H, this.rowClues, this.colClues, new Int8Array(this.g));
    return s;
  }
  enqueue(id) {
    if (!this.inQ[id]) {
      this.inQ[id] = 1;
      this.q.push(id);
    }
  }
  setCell(r, c, v) {
    const idx = r * this.W + c;
    const cur = this.g[idx];
    if (cur === v) return;
    if (cur !== 0) {
      this.bad = true;
      return;
    }
    this.g[idx] = v;
    this.enqueue(r);
    this.enqueue(this.H + c);
  }
  // Propagate the queued lines to a fixed point. Returns false on contradiction.
  propagate() {
    const { W, H } = this;
    while (this.qHead < this.q.length && !this.bad) {
      const id = this.q[this.qHead++];
      this.inQ[id] = 0;
      if (id < H) {
        const r = id;
        const cells = this.g.subarray(r * W, r * W + W);
        if (!solveLine(this.rowClues[r], cells, W, this.forced)) {
          this.bad = true;
          break;
        }
        for (let c = 0; c < W; c++) {
          if (this.forced[c] !== 0) this.setCell(r, c, this.forced[c]);
        }
      } else {
        const c = id - H;
        for (let r = 0; r < H; r++) this.colBuf[r] = this.g[r * W + c];
        if (!solveLine(this.colClues[c], this.colBuf, H, this.forced)) {
          this.bad = true;
          break;
        }
        for (let r = 0; r < H; r++) {
          if (this.forced[r] !== 0) this.setCell(r, c, this.forced[r]);
        }
      }
    }
    this.q.length = 0;
    this.qHead = 0;
    this.inQ.fill(0);
    return !this.bad;
  }
  enqueueAll() {
    for (let i = 0; i < this.H + this.W; i++) this.enqueue(i);
  }
  unknownCount() {
    let n = 0;
    for (let i = 0; i < this.g.length; i++) if (this.g[i] === 0) n++;
    return n;
  }
  isSolved() {
    return this.unknownCount() === 0;
  }
  // Try setting cell (r,c) to v and propagating. Returns the child solver, or
  // null on contradiction.
  trySet(r, c, v) {
    const t = this.clone();
    t.setCell(r, c, v);
    if (!t.propagate()) return null;
    return t;
  }
}

// Pick the branch cell: first unknown cell of the line (row or column) with
// the fewest unknown cells. Deterministic.
function pickBranch(s) {
  const { W, H, g } = s;
  let bestLine = -1;
  let bestCount = 1e9;
  let bestIsRow = true;
  for (let r = 0; r < H; r++) {
    let n = 0;
    for (let c = 0; c < W; c++) if (g[r * W + c] === 0) n++;
    if (n > 0 && n < bestCount) {
      bestCount = n;
      bestLine = r;
      bestIsRow = true;
    }
  }
  for (let c = 0; c < W; c++) {
    let n = 0;
    for (let r = 0; r < H; r++) if (g[r * W + c] === 0) n++;
    if (n > 0 && n < bestCount) {
      bestCount = n;
      bestLine = c;
      bestIsRow = false;
    }
  }
  if (bestLine < 0) return null;
  if (bestIsRow) {
    for (let c = 0; c < W; c++) {
      if (g[bestLine * W + c] === 0) return [bestLine, c];
    }
  } else {
    for (let r = 0; r < H; r++) {
      if (g[r * W + bestLine] === 0) return [r, bestLine];
    }
  }
  return null;
}

// Probing phase: for each unknown cell, try both values with propagation.
// A contradiction forces the opposite value; cells forced identically in
// both conditional propagations are forced too. Returns the (possibly
// improved) solver, or null if the puzzle is contradictory (never happens
// for a generated puzzle). budget.probes caps the number of probe
// propagations; budget.rounds caps full passes.
function probePhase(s, budget) {
  const { W, H } = s;
  let probes = 0;
  for (let round = 0; round < budget.rounds; round++) {
    let progress = false;
    for (let idx = 0; idx < W * H; idx++) {
      if (probes >= budget.probes) return s;
      if (s.g[idx] !== 0) continue;
      const r = (idx / W) | 0;
      const c = idx % W;
      const t1 = s.trySet(r, c, 1);
      probes++;
      if (t1 === null) {
        s.setCell(r, c, -1);
        if (!s.propagate()) return null;
        progress = true;
        continue;
      }
      if (t1.isSolved()) return t1;
      if (probes >= budget.probes) return s;
      const t2 = s.trySet(r, c, -1);
      probes++;
      if (t2 === null) {
        s.setCell(r, c, 1);
        if (!s.propagate()) return null;
        progress = true;
        continue;
      }
      if (t2.isSolved()) return t2;
      // Intersection: cells forced the same way in both branches are forced.
      let forcedAny = false;
      for (let j = 0; j < W * H; j++) {
        if (s.g[j] === 0 && t1.g[j] !== 0 && t1.g[j] === t2.g[j]) {
          s.setCell((j / W) | 0, j % W, t1.g[j]);
          forcedAny = true;
        }
      }
      if (forcedAny) {
        if (!s.propagate()) return null;
        progress = true;
      }
      if (s.isSolved()) return s;
    }
    if (s.isSolved()) return s;
    if (!progress) break;
  }
  return s;
}

// DFS with propagation at every node. budget.nodes caps node expansions.
// Iterative explicit stack; branch order: filled first, then empty.
function dfsPhase(root, budget) {
  let nodes = 0;
  const stack = [{ s: root, tried: 0, cell: null }];
  while (stack.length > 0) {
    const frame = stack[stack.length - 1];
    if (frame.s.isSolved()) return frame.s;
    if (nodes >= budget.nodes) return null;
    if (frame.cell === null) {
      frame.cell = pickBranch(frame.s);
      if (frame.cell === null) return frame.s.isSolved() ? frame.s : null;
    }
    if (frame.tried >= 2) {
      stack.pop();
      continue;
    }
    const [r, c] = frame.cell;
    const v = frame.tried === 0 ? 1 : -1;
    frame.tried++;
    nodes++;
    const child = frame.s.trySet(r, c, v);
    if (child === null) continue;
    if (child.isSolved()) return child;
    stack.push({ s: child, tried: 0, cell: null });
  }
  return null;
}

// ---------- deterministic PRNG (fixed seed: two runs agree byte for byte) ----------
function makeRng(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// Count DP for line placements (same transitions as solveLine's pref).
// cnt[i][j]: ways to place the first i blocks within [0, j), clean tail.
const cnt = new Float64Array((MAXK + 1) * (MAXN + 1));
function placementCounts(clues, cells, n) {
  const k = clues.length;
  const W = n + 1;
  for (let j = 0; j <= n; j++) cnt[j] = hasFArr[j] === 0 ? 1 : 0;
  for (let i = 1; i <= k; i++) {
    const b = clues[i - 1];
    const row = i * W;
    const prev = (i - 1) * W;
    cnt[row] = 0;
    for (let j = 1; j <= n; j++) {
      let v = 0;
      if (cells[j - 1] !== 1) v += cnt[row + j - 1];
      if (j >= b && hasEArr[j] - hasEArr[j - b] === 0) {
        const sep = j - b - 1;
        if ((sep < 0 || cells[sep] !== 1)) v += cnt[prev + (sep < 0 ? 0 : sep)];
      }
      cnt[row + j] = v;
    }
  }
  return cnt[k * W + n];
}

// Sample one placement uniformly among those consistent with `cells`
// (0 unknown, 1 filled, -1 empty). Returns Int8Array(n) of 1/-1, or null
// when the line is infeasible. Needs hasFArr/hasEArr filled for this line:
// callers fill them via linePrefix below.
function linePrefix(cells, n) {
  hasFArr[0] = 0;
  hasEArr[0] = 0;
  for (let j = 0; j < n; j++) {
    const c = cells[j];
    hasFArr[j + 1] = hasFArr[j] + (c === 1 ? 1 : 0);
    hasEArr[j + 1] = hasEArr[j] + (c === -1 ? 1 : 0);
  }
}

function samplePlacement(clues, cells, n, rng) {
  linePrefix(cells, n);
  const total = placementCounts(clues, cells, n);
  if (total <= 0) return null;
  const k = clues.length;
  const W = n + 1;
  const out = new Int8Array(n);
  let i = k;
  let j = n;
  while (i > 0 || j > 0) {
    if (i === 0) {
      out[j - 1] = -1;
      j--;
      continue;
    }
    const b = clues[i - 1];
    const row = i * W;
    const prev = (i - 1) * W;
    let wA = 0;
    let wB = 0;
    if (j > 0 && cells[j - 1] !== 1) wA = cnt[row + j - 1];
    if (j >= b && hasEArr[j] - hasEArr[j - b] === 0) {
      const sep = j - b - 1;
      if (sep < 0 || cells[sep] !== 1) wB = cnt[prev + (sep < 0 ? 0 : sep)];
    }
    const tot = wA + wB;
    if (tot <= 0) return null;
    if (rng() * tot < wA) {
      out[j - 1] = -1;
      j--;
    } else {
      for (let t = j - b; t < j; t++) out[t] = 1;
      const sep = j - b - 1;
      if (sep >= 0) out[sep] = -1;
      j = sep < 0 ? 0 : sep;
      i--;
    }
  }
  return out;
}

// Row-by-row construction with backtracking: fix one whole row at a time by
// sampling a placement consistent with the cells propagation has already
// forced, propagate, and backtrack on contradiction. A whole row fixes
// ~n cells at once, so contradictions surface in H steps instead of W*H.
function rowSearchPhase(root, budget) {
  const { W, H } = root;
  const order = [];
  for (let r = 0; r < H; r++) {
    let unk = 0;
    for (let c = 0; c < W; c++) if (root.g[r * W + c] === 0) unk++;
    if (unk > 0) order.push(r);
  }
  if (order.length === 0) return root.isSolved() ? root : null;
  const rng = makeRng(0xc0ffee);
  let attempts = 0;
  const stack = [{ pos: 0, state: root, tries: 0 }];
  while (stack.length > 0) {
    const frame = stack[stack.length - 1];
    if (frame.pos >= order.length) {
      if (frame.state.isSolved()) return frame.state;
      stack.pop();
      continue;
    }
    if (frame.tries >= budget.perRow || attempts >= budget.total) {
      stack.pop();
      continue;
    }
    const r = order[frame.pos];
    // Row already fixed by propagation: move on without spending an attempt.
    let unk = 0;
    for (let c = 0; c < W; c++) if (frame.state.g[r * W + c] === 0) unk++;
    if (unk === 0) {
      frame.pos++;
      continue;
    }
    const cells = frame.state.g.subarray(r * W, r * W + W);
    const place = samplePlacement(root.rowClues[r], cells, W, rng);
    frame.tries++;
    attempts++;
    if (place === null) {
      stack.pop();
      continue;
    }
    const child = frame.state.clone();
    for (let c = 0; c < W; c++) child.setCell(r, c, place[c]);
    if (!child.propagate()) continue;
    if (child.isSolved()) return child;
    stack.push({ pos: frame.pos + 1, state: child, tries: 0 });
  }
  return null;
}

// DFS with probing at every node (the reference search's shape): after each
// branch, probe to a fixed point. Powerful on mid-size puzzles; too costly
// on the largest ones, so callers bound it by puzzle size.
function dfsProbePhase(root, budget) {
  let nodes = 0;
  const stack = [{ s: root, tried: 0, cell: null }];
  while (stack.length > 0) {
    const frame = stack[stack.length - 1];
    if (frame.s.isSolved()) return frame.s;
    if (nodes >= budget.nodes) return null;
    if (frame.cell === null) {
      frame.cell = pickBranch(frame.s);
      if (frame.cell === null) return frame.s.isSolved() ? frame.s : null;
    }
    if (frame.tried >= 2) {
      stack.pop();
      continue;
    }
    const [r, c] = frame.cell;
    const v = frame.tried === 0 ? 1 : -1;
    frame.tried++;
    nodes++;
    let child = frame.s.trySet(r, c, v);
    if (child === null) continue;
    child = probePhase(child, { probes: 200000, rounds: 100 });
    if (child === null) continue;
    if (child.isSolved()) return child;
    stack.push({ s: child, tried: 0, cell: null });
  }
  return null;
}

function solvePuzzle(W, H, rowClues, colClues) {
  const cells = W * H;
  const big = cells >= 3000;
  const s = new Solver(W, H, rowClues, colClues);
  s.enqueueAll();
  if (!s.propagate()) return s; // contradictory input; answer partial grid
  if (s.isSolved()) return s;
  // Probing to a fixed point: the workhorse. On mid-size puzzles it
  // collapses the grid (i005: 1874 -> 26 unknowns); on the largest ones it
  // stalls, and the phases below take over.
  const p = probePhase(s, { probes: 200000, rounds: 100 });
  if (p === null) return s;
  if (p.isSolved()) return p;
  if (!big) {
    const dp = dfsProbePhase(p, { nodes: 300 });
    if (dp !== null) return dp;
    const rs = rowSearchPhase(p, { perRow: 40, total: 3000 });
    if (rs !== null) return rs;
    const d = dfsPhase(p, { nodes: 1500 });
    return d ?? p;
  }
  const rs = rowSearchPhase(p, { perRow: 80, total: 8000 });
  if (rs !== null) return rs;
  const d = dfsPhase(p, { nodes: 1500 });
  return d ?? p;
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const rowClues = [];
  const colClues = [];
  for (let r = 0; r < H; r++) {
    const t = (lines[1 + r] ?? '').trim();
    rowClues.push(t === '' || t === '0' ? [] : t.split(/\s+/).map(Number));
  }
  for (let c = 0; c < W; c++) {
    const t = (lines[1 + H + c] ?? '').trim();
    colClues.push(t === '' || t === '0' ? [] : t.split(/\s+/).map(Number));
  }
  return { W, H, rowClues, colClues };
}

function gridText(s) {
  const { W, H, g } = s;
  const out = [];
  for (let r = 0; r < H; r++) {
    let line = '';
    for (let c = 0; c < W; c++) line += g[r * W + c] === 1 ? '#' : '.';
    out.push(line);
  }
  return out.join('\n') + '\n';
}

for (const id of readdirSync(INPUT).sort()) {
  const text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8');
  const { W, H, rowClues, colClues } = parsePuzzle(text);
  const solved = solvePuzzle(W, H, rowClues, colClues);
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), gridText(solved));
}
