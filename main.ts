// Rubik's Cube solver — an original two-phase implementation of Kociemba's algorithm,
// written from the competition spec (generator/subject/cube.mjs) for this bounty.
// Node 22, stdlib only, no network, no clock, no randomness: every search budget is a
// node count, so two executions write the same bytes.
//
// Phase 1 reaches the subgroup G1 (corners oriented, edges oriented, UD-slice edges in
// the slice) with any of the 18 moves; phase 2 solves inside G1 with U/D quarter turns
// and R2/L2/F2/B2 half turns only. Coordinates are pruned by combined tables built once
// at startup by breadth-first search, so the per-cube search stays small.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- spec: faces, moves, cubie tables (cube.mjs header) ----------
const FACES = 'URFDLB';
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
// The six quarter turns as cubie permutations / orientation deltas.
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
// Facelet indices of each corner / edge position (Kociemba order, 0-based).
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// ---------- small combinatorial tables ----------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POW3 = [1, 3, 9, 27, 81, 243, 729];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(5).fill(0));
  CNK[n][0] = 1;
  for (let k = 1; k <= 4 && k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
}
// The G1 moves, as move numbers: U, U2, U', D, D2, D', R2, L2, F2, B2.
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
// Phase-1 move order: R/L/F/B first (they change the phase-1 coordinates), U/D last.
const P1_ORDER = [3, 4, 5, 12, 13, 14, 6, 7, 8, 15, 16, 17, 0, 1, 2, 9, 10, 11];
// Slice coordinate of the solved slice set {8,9,10,11} (colex rank).
const SLICE_SOLVED = CNK[8][1] + CNK[9][2] + CNK[10][3] + CNK[11][4]; // 494

// ---------- facelet string <-> cubie state ----------
export function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Array(8).fill(false);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      if (CORNER_COLOR[k][0] === s[CORNER_FACELET[i][ori]] && CORNER_COLOR[k][1] === col1 && CORNER_COLOR[k][2] === col2) { j = k; break; }
    }
    if (j < 0 || seenC[j]) return null;
    seenC[j] = true;
    cp[i] = j;
    co[i] = ori;
  }
  const seenE = new Array(12).fill(false);
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = -1;
    let o = 0;
    for (let k = 0; k < 12; k++) if (EDGE_COLOR[k][0] === a && EDGE_COLOR[k][1] === b) { j = k; break; }
    if (j < 0) {
      for (let k = 0; k < 12; k++) if (EDGE_COLOR[k][0] === b && EDGE_COLOR[k][1] === a) { j = k; break; }
      o = 1;
    }
    if (j < 0 || seenE[j]) return null;
    seenE[j] = true;
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

export function toFacelets(st) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + st.co[i]) % 3]] = CORNER_COLOR[st.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + st.eo[i]) % 2]] = EDGE_COLOR[st.ep[i]][n];
  return out.join('');
}

// Apply one move (face*3+power) to a cubie state, returning a fresh state.
export function applyMove(st, m) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  let cp = st.cp;
  let co = st.co;
  let ep = st.ep;
  let eo = st.eo;
  for (let k = 0; k < times; k++) {
    const ncp = new Array(8);
    const nco = new Array(8);
    const nep = new Array(12);
    const neo = new Array(12);
    const bcp = BASIC_CP[f];
    const bco = BASIC_CO[f];
    const bep = BASIC_EP[f];
    const beo = BASIC_EO[f];
    for (let to = 0; to < 8; to++) { ncp[to] = cp[bcp[to]]; nco[to] = (co[bcp[to]] + bco[to]) % 3; }
    for (let to = 0; to < 12; to++) { nep[to] = ep[bep[to]]; neo[to] = (eo[bep[to]] + beo[to]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
  }
  return { cp, co, ep, eo };
}

export function applyMoves(st, moves) {
  let cur = st;
  for (const m of moves) cur = applyMove(cur, m);
  return cur;
}

// ---------- coordinates ----------
export function twistOf(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t += co[i] * POW3[i];
  return t;
}
export function flipOf(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f += eo[i] * (1 << i);
  return f;
}
// Colex rank of the positions holding the four UD-slice edges (ep >= 8).
export function sliceOf(ep) {
  let s = 0;
  let k = 0;
  for (let p = 0; p < 12; p++) {
    if (ep[p] >= 8) { k++; s += CNK[p][k]; }
  }
  return s;
}
// Lehmer code of a permutation of 0..n-1.
export function permIndex(p) {
  const n = p.length;
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
export function permFromIndex(idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (idx / f) | 0;
    idx -= d * f;
    out[i] = avail[d];
    avail.splice(d, 1);
  }
  return out;
}
export function twistToCo(t) {
  const co = new Array(8);
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
export function flipToEo(f) {
  const eo = new Array(12);
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f & 1; sum += eo[i]; f >>= 1; }
  eo[11] = sum % 2;
  return eo;
}
// Colex unranking: the four positions of a slice coordinate.
export function sliceToPos(s) {
  const pos = new Array(4);
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CNK[p + 1][k] <= s) p++;
    s -= CNK[p][k];
    pos[k - 1] = p;
  }
  return pos;
}

// ---------- move tables (built once at startup) ----------
// TW[t*18+m], FL[f*18+m], SL[s*18+m]: phase-1 coordinates under the 18 moves.
// CPM[c*10+g], EPM[e*10+g], S2M[s*10+g]: phase-2 coordinates under the 10 G1 moves.
let TW;
let FL;
let SL;
let CPM;
let EPM;
let S2M;
// Single-coordinate pruning tables (BFS distance to solved, 255 = unreached).
let TW_P;
let FL_P;
let SL_P;
let CP_P;
let EP_P;
let S2_P;
// Combined pruning tables.
let SF_P; // (slice, flip)
let ST_P; // (slice, twist)
let CS_P; // (corner perm, slice perm)
let ES_P; // (edge perm, slice perm)
// Phase-1 BFS must use all 18 moves: U/D permute the orientation bits between
// positions, so they are not self-loops on the twist/flip coordinates (only the
// slice coordinate is untouched by them).
const ALL_MOVES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
// All G1 move indices, and the ones that move the slice (R2/L2/F2/B2).
const G1_MOVES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
const G1_SLICE_MOVES = [6, 7, 8, 9];

function buildMoveTables() {
  TW = new Uint16Array(2187 * 18);
  {
    const co = new Array(8);
    const tmp = new Array(8);
    for (let t = 0; t < 2187; t++) {
      const dec = twistToCo(t);
      for (let m = 0; m < 18; m++) {
        for (let i = 0; i < 8; i++) co[i] = dec[i];
        const f = (m / 3) | 0;
        const times = (m % 3) + 1;
        for (let k = 0; k < times; k++) {
          const bcp = BASIC_CP[f];
          const bco = BASIC_CO[f];
          for (let to = 0; to < 8; to++) tmp[to] = (co[bcp[to]] + bco[to]) % 3;
          for (let to = 0; to < 8; to++) co[to] = tmp[to];
        }
        TW[t * 18 + m] = twistOf(co);
      }
    }
  }
  FL = new Uint16Array(2048 * 18);
  {
    const eo = new Array(12);
    const tmp = new Array(12);
    for (let f0 = 0; f0 < 2048; f0++) {
      const dec = flipToEo(f0);
      for (let m = 0; m < 18; m++) {
        for (let i = 0; i < 12; i++) eo[i] = dec[i];
        const f = (m / 3) | 0;
        const times = (m % 3) + 1;
        for (let k = 0; k < times; k++) {
          const bep = BASIC_EP[f];
          const beo = BASIC_EO[f];
          for (let to = 0; to < 12; to++) tmp[to] = (eo[bep[to]] + beo[to]) % 2;
          for (let to = 0; to < 12; to++) eo[to] = tmp[to];
        }
        FL[f0 * 18 + m] = flipOf(eo);
      }
    }
  }
  SL = new Uint16Array(495 * 18);
  {
    const isS = new Array(12);
    const tmp = new Array(12);
    const ep = new Array(12);
    for (let s = 0; s < 495; s++) {
      const pos = sliceToPos(s);
      for (let m = 0; m < 18; m++) {
        for (let i = 0; i < 12; i++) isS[i] = false;
        for (const p of pos) isS[p] = true;
        const f = (m / 3) | 0;
        const times = (m % 3) + 1;
        for (let k = 0; k < times; k++) {
          const bep = BASIC_EP[f];
          for (let to = 0; to < 12; to++) tmp[to] = isS[bep[to]];
          for (let to = 0; to < 12; to++) isS[to] = tmp[to];
        }
        for (let i = 0; i < 12; i++) ep[i] = isS[i] ? 8 : 0;
        SL[s * 18 + m] = sliceOf(ep);
      }
    }
  }
  CPM = new Uint16Array(40320 * 10);
  EPM = new Uint16Array(40320 * 10);
  {
    // Edge moves are applied to a full 12-edge array: a half turn's intermediate
    // quarter turn takes edges across the slice boundary, so the 8-edge and
    // 4-edge fragments alone cannot carry it.
    const cp = new Array(8);
    const ep12 = new Array(12);
    const tmp8 = new Array(8);
    const tmp12 = new Array(12);
    for (let c = 0; c < 40320; c++) {
      const dec = permFromIndex(c, 8);
      for (let g = 0; g < 10; g++) {
        const mv = G1[g];
        const f = (mv / 3) | 0;
        const times = (mv % 3) + 1;
        for (let i = 0; i < 8; i++) cp[i] = dec[i];
        for (let k = 0; k < times; k++) {
          const bcp = BASIC_CP[f];
          for (let to = 0; to < 8; to++) tmp8[to] = cp[bcp[to]];
          for (let to = 0; to < 8; to++) cp[to] = tmp8[to];
        }
        CPM[c * 10 + g] = permIndex(cp);
        for (let i = 0; i < 8; i++) ep12[i] = dec[i];
        for (let i = 8; i < 12; i++) ep12[i] = i;
        for (let k = 0; k < times; k++) {
          const bep = BASIC_EP[f];
          for (let to = 0; to < 12; to++) tmp12[to] = ep12[bep[to]];
          for (let to = 0; to < 12; to++) ep12[to] = tmp12[to];
        }
        EPM[c * 10 + g] = permIndex(ep12.slice(0, 8));
      }
    }
  }
  S2M = new Uint16Array(24 * 10);
  {
    const ep12 = new Array(12);
    const tmp12 = new Array(12);
    for (let v = 0; v < 24; v++) {
      const dec = permFromIndex(v, 4);
      for (let g = 0; g < 10; g++) {
        const mv = G1[g];
        const f = (mv / 3) | 0;
        const times = (mv % 3) + 1;
        for (let i = 0; i < 8; i++) ep12[i] = i;
        for (let i = 0; i < 4; i++) ep12[i + 8] = dec[i] + 8;
        for (let k = 0; k < times; k++) {
          const bep = BASIC_EP[f];
          for (let to = 0; to < 12; to++) tmp12[to] = ep12[bep[to]];
          for (let to = 0; to < 12; to++) ep12[to] = tmp12[to];
        }
        S2M[v * 10 + g] = permIndex([ep12[8] - 8, ep12[9] - 8, ep12[10] - 8, ep12[11] - 8]);
      }
    }
  }
}

// BFS distance table over one coordinate.
function bfsSingle(move, n, stride, start, moves) {
  const tab = new Uint8Array(n).fill(255);
  const q = new Int32Array(n);
  tab[start] = 0;
  q[0] = start;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const cur = q[head++];
    const d = tab[cur];
    const base = cur * stride;
    for (let i = 0; i < moves.length; i++) {
      const ni = move[base + moves[i]];
      if (tab[ni] === 255) { tab[ni] = d + 1; q[tail++] = ni; }
    }
  }
  return tab;
}

// BFS distance table over a pair of coordinates.
function bfsPair(moveA, nA, strideA, moveB, nB, strideB, startA, startB, moves) {
  const tab = new Uint8Array(nA * nB).fill(255);
  const q = new Int32Array(nA * nB);
  const s0 = startA * nB + startB;
  tab[s0] = 0;
  q[0] = s0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const cur = q[head++];
    const d = tab[cur];
    const a = (cur / nB) | 0;
    const b = cur - a * nB;
    const baseA = a * strideA;
    const baseB = b * strideB;
    for (let i = 0; i < moves.length; i++) {
      const mv = moves[i];
      const ni = moveA[baseA + mv] * nB + moveB[baseB + mv];
      if (tab[ni] === 255) { tab[ni] = d + 1; q[tail++] = ni; }
    }
  }
  return tab;
}

function buildPruningTables() {
  TW_P = bfsSingle(TW, 2187, 18, 0, ALL_MOVES);
  FL_P = bfsSingle(FL, 2048, 18, 0, ALL_MOVES);
  SL_P = bfsSingle(SL, 495, 18, SLICE_SOLVED, ALL_MOVES);
  CP_P = bfsSingle(CPM, 40320, 10, 0, G1_MOVES);
  EP_P = bfsSingle(EPM, 40320, 10, 0, G1_MOVES);
  S2_P = bfsSingle(S2M, 24, 10, 0, G1_SLICE_MOVES);
  SF_P = bfsPair(SL, 495, 18, FL, 2048, 18, SLICE_SOLVED, 0, ALL_MOVES);
  ST_P = bfsPair(SL, 495, 18, TW, 2187, 18, SLICE_SOLVED, 0, ALL_MOVES);
  CS_P = bfsPair(CPM, 40320, 10, S2M, 24, 10, 0, 0, G1_MOVES);
  ES_P = bfsPair(EPM, 40320, 10, S2M, 24, 10, 0, 0, G1_MOVES);
}

// ---------- search ----------
// All budgets are node counts, never the clock, so two runs are byte-identical.
const CAP = { cap: true };
const ATTEMPT_CAP = { attemptCap: true };
let nodes = 0;
let nodeCap = 0;
let attemptNodes = 0;
let attemptCap = 150000;
let p1Tried = 0;
let stopSearch = false;
let totalMaxCur = 20;
let startCube = null;
let foundMoves = null;
const path1 = new Array(12);
const path2 = new Array(18);

function prune1(tw, fl, sl) {
  const a = SF_P[sl * 2048 + fl];
  const b = ST_P[sl * 2187 + tw];
  return a > b ? a : b;
}
function prune2(cp, ep, s2) {
  const a = CS_P[cp * 24 + s2];
  const b = ES_P[ep * 24 + s2];
  return a > b ? a : b;
}

// Phase-1 depth-first search to maxDepth; on reaching G1, tries phase 2.
// Returns true when a complete solution was recorded.
function dfs1(tw, fl, sl, depth, maxDepth, prevFace, path) {
  if (stopSearch) return true;
  if (++nodes > nodeCap) throw CAP;
  if (prune1(tw, fl, sl) > maxDepth - depth) return false;
  if (depth === maxDepth) {
    if (tw === 0 && fl === 0 && sl === SLICE_SOLVED) return tryPhase2(path, maxDepth);
    return false;
  }
  for (let i = 0; i < 18; i++) {
    const m = P1_ORDER[i];
    const f = (m / 3) | 0;
    if (f === prevFace) continue;
    if (prevFace >= 0 && f === ((prevFace + 3) % 6) && f < prevFace) continue;
    path[depth] = m;
    if (dfs1(TW[tw * 18 + m], FL[fl * 18 + m], SL[sl * 18 + m], depth + 1, maxDepth, f, path)) return true;
    if (stopSearch) return true;
  }
  return false;
}

// Phase-2 depth-first search to maxDepth; returns true when solved at that depth.
function dfs2(cp, ep, s2, depth, maxDepth, prevFace, path) {
  if (stopSearch) return true;
  if (++nodes > nodeCap) throw CAP;
  if (++attemptNodes > attemptCap) throw ATTEMPT_CAP;
  if (prune2(cp, ep, s2) > maxDepth - depth) return false;
  if (depth === maxDepth) return cp === 0 && ep === 0 && s2 === 0;
  for (let g = 0; g < 10; g++) {
    const m = G1[g];
    const f = (m / 3) | 0;
    if (f === prevFace) continue;
    if (prevFace >= 0 && f === ((prevFace + 3) % 6) && f < prevFace) continue;
    path[depth] = g;
    if (dfs2(CPM[cp * 10 + g], EPM[ep * 10 + g], S2M[s2 * 10 + g], depth + 1, maxDepth, f, path)) return true;
    if (stopSearch) return true;
  }
  return false;
}

// A phase-1 solution was found (path[0..d1)); try to finish it inside G1.
// One prefix gets a bounded attempt: proving a long phase 2 does not exist must
// not eat the whole stage budget; the next prefix may finish short.
function tryPhase2(path, d1) {
  p1Tried++;
  const st = applyMoves(startCube, path.slice(0, d1));
  const cp0 = permIndex(st.cp);
  const ep0 = permIndex(st.ep.slice(0, 8));
  const s20 = permIndex([st.ep[8] - 8, st.ep[9] - 8, st.ep[10] - 8, st.ep[11] - 8]);
  const lo = prune2(cp0, ep0, s20);
  attemptNodes = 0;
  try {
    for (let d2 = lo; d2 <= totalMaxCur - d1; d2++) {
      if (dfs2(cp0, ep0, s20, 0, d2, -1, path2)) {
        foundMoves = path.slice(0, d1).concat(path2.slice(0, d2).map((g) => G1[g]));
        stopSearch = true;
        return true;
      }
      if (stopSearch) return true;
    }
  } catch (e) {
    if (e !== ATTEMPT_CAP) throw e;
  }
  return false;
}

// Stages: [total move cap, stage node cap, per-attempt phase-2 node cap]. Earlier
// stages aim short; later ones guarantee an answer (phase 1 <= 12 and phase 2 <= 18
// always exist, so total <= 30 does).
let STAGES = [[19, 1000000, 150000], [20, 9000000, 150000], [21, 9000000, 150000], [22, 5000000, 150000], [24, 5000000, 200000], [30, 8000000, 300000]];
// Test-only: replace the stage table.
export function setStages(s) { STAGES = s; }

export function solveCube(st) {
  const tw0 = twistOf(st.co);
  const fl0 = flipOf(st.eo);
  const sl0 = sliceOf(st.ep);
  const p1lo = prune1(tw0, fl0, sl0);
  startCube = st;
  for (const stage of STAGES) {
    totalMaxCur = stage[0];
    nodeCap = stage[1];
    attemptCap = stage[2];
    nodes = 0;
    stopSearch = false;
    foundMoves = null;
    try {
      for (let d1 = p1lo; d1 <= 12 && d1 <= totalMaxCur; d1++) {
        if (dfs1(tw0, fl0, sl0, 0, d1, -1, path1)) break;
        if (stopSearch) break;
      }
    } catch (e) {
      if (e !== CAP) throw e;
    }
    if (foundMoves) return foundMoves;
  }
  return null;
}

export function tableStats() {
  const mx = (t) => {
    let m = 0;
    for (let i = 0; i < t.length; i++) if (t[i] !== 255 && t[i] > m) m = t[i];
    return m;
  };
  return {
    twistMax: mx(TW_P), flipMax: mx(FL_P), sliceMax: mx(SL_P),
    sliceFlipMax: mx(SF_P), sliceTwistMax: mx(ST_P),
    cpMax: mx(CP_P), epMax: mx(EP_P), slice2Max: mx(S2_P),
    cpSliceMax: mx(CS_P), epSliceMax: mx(ES_P),
  };
}

export function buildAll() {
  buildMoveTables();
  buildPruningTables();
}

function main() {
  buildAll();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    let text = '';
    try {
      text = readFileSync(join(I, id, 'cube.txt'), 'utf8');
      const st = fromFacelets(text.trim());
      let moves = null;
      if (st) {
        try { moves = solveCube(st); } catch (e) { moves = null; }
      }
      const out = moves ? moves.map((m) => MOVE_NAMES[m]).join(' ') : '';
      mkdirSync(join(O, id), { recursive: true });
      writeFileSync(join(O, id, 'solution.txt'), out + '\n');
    } catch (e) {
      try {
        mkdirSync(join(O, id), { recursive: true });
        writeFileSync(join(O, id, 'solution.txt'), '\n');
      } catch (e2) { /* nothing more can be done for this instance */ }
    }
  }
}

// (Entry point: see the end of this file, after every declaration, so no
// top-level `let` is still in its temporal dead zone when main() runs.)

// ---------- self-check (used by tests, not by main) ----------
// Verifies every move table against direct cubie application on random states.
// Phase-1 tables are checked on arbitrary states; phase-2 tables on states in G1
// (built by applying G1 moves to the solved cube).
export function checkTables(trials) {
  const solved = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  const rnd = (n) => (Math.random() * n) | 0;
  let n = 0;
  for (let i = 0; i < trials; i++) {
    // Arbitrary state: random 18-move scramble.
    let st = solved;
    for (let k = 0; k < 18; k++) st = applyMove(st, rnd(18));
    const tw = twistOf(st.co);
    const fl = flipOf(st.eo);
    const sl = sliceOf(st.ep);
    for (let m = 0; m < 18; m++) {
      const st2 = applyMove(st, m);
      if (TW[tw * 18 + m] !== twistOf(st2.co)) return 'TW mismatch';
      if (FL[fl * 18 + m] !== flipOf(st2.eo)) return 'FL mismatch';
      if (SL[sl * 18 + m] !== sliceOf(st2.ep)) return 'SL mismatch';
      n++;
    }
    // G1 state: random G1 moves from solved.
    let g = solved;
    for (let k = 0; k < 18; k++) g = applyMove(g, G1[rnd(10)]);
    const cp = permIndex(g.cp);
    const ep = permIndex(g.ep.slice(0, 8));
    const s2 = permIndex([g.ep[8] - 8, g.ep[9] - 8, g.ep[10] - 8, g.ep[11] - 8]);
    for (let gi = 0; gi < 10; gi++) {
      const g2 = applyMove(g, G1[gi]);
      if (CPM[cp * 10 + gi] !== permIndex(g2.cp)) return 'CPM mismatch';
      if (EPM[ep * 10 + gi] !== permIndex(g2.ep.slice(0, 8))) return 'EPM mismatch';
      if (S2M[s2 * 10 + gi] !== permIndex([g2.ep[8] - 8, g2.ep[9] - 8, g2.ep[10] - 8, g2.ep[11] - 8])) return 'S2M mismatch';
      n++;
    }
  }
  return 'ok ' + n;
}
// Test-only accessors for the built tables.
export function getMoveTables() { return { TW, FL, SL, CPM, EPM, S2M }; }
export function getPruneTables() { return { TW_P, FL_P, SL_P, CP_P, EP_P, S2_P, SF_P, ST_P, CS_P, ES_P }; }

// ---------- diagnostics (test-only) ----------
export function solveCubeDebug(st) {
  const tw0 = twistOf(st.co);
  const fl0 = flipOf(st.eo);
  const sl0 = sliceOf(st.ep);
  const p1lo = prune1(tw0, fl0, sl0);
  startCube = st;
  const log = [];
  for (const stage of STAGES) {
    totalMaxCur = stage[0];
    nodeCap = stage[1];
    attemptCap = stage[2];
    nodes = 0;
    stopSearch = false;
    foundMoves = null;
    p1Tried = 0;
    let capHit = false;
    try {
      for (let d1 = p1lo; d1 <= 12 && d1 <= totalMaxCur; d1++) {
        if (dfs1(tw0, fl0, sl0, 0, d1, -1, path1)) break;
        if (stopSearch) break;
      }
    } catch (e) {
      if (e !== CAP) throw e;
      capHit = true;
    }
    log.push({ totalMax: stage[0], nodes, capHit, p1Tried, found: foundMoves ? foundMoves.length : null });
    if (foundMoves) return { moves: foundMoves, stages: log };
  }
  return { moves: null, stages: log };
}

// ---------- entry point (last, so every declaration above has run) ----------
import { pathToFileURL } from 'node:url';
const isMain = !!process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isMain) main();
