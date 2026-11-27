// png-squeeze: squeeze a 1280x720 RGBA screenshot into the smallest lossless PNG.
//
// One program answers every instance in one run: it reads each
// /input/<id>/image.png, decodes it, screens the image's forms (palette by
// count and by luminance; grey / RGB / grey+alpha / RGBA, with a tRNS key
// when one exists) and filters (unfiltered, fewest-distinct-pairs, brute
// force) by zlib level 6, then writes the winner with a from-scratch
// optimal-parse DEFLATE encoder (hash-chain match finding, shortest-path
// re-parsing under optimal length-limited Huffman codes, 256 KiB blocks),
// falling back to zlib level 9 when that stream is larger or fails to
// round-trip. The output is written to /output/<id>/image.png.
//
// Deterministic: every choice follows from the image's bytes alone, never
// from the clock or the environment, so two runs write identical bytes.

import { readFileSync, writeFileSync, mkdirSync, readdirSync, existsSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

// zlite: a small optimal-parse DEFLATE encoder, written from scratch.
// Design: hash-chain match finding (cached per position), greedy lazy
// matching for first frequencies, then shortest-path (DP) re-parsing with
// Huffman costs, fixed-size blocks with per-block dynamic Huffman tables,
// and a fixed-Huffman fallback when dynamic would not win.
// Only Node builtins are used by the caller for the zlib wrapper check;
// this module emits raw DEFLATE bits itself.

// ---- DEFLATE tables: length codes 257..285, distance codes 0..29 ----
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// length symbol and extra bits for a match length 3..258
// (Uint16: length symbols run to 285, past a byte's range)
const LEN_SYM = new Uint16Array(259);
const LEN_EXT = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  for (let v = LEN_BASE[s]; v <= (s === 28 ? 258 : LEN_BASE[s + 1] - 1); v++) {
    LEN_SYM[v] = 257 + s;
    LEN_EXT[v] = LEN_EXTRA[s];
  }
}
// distance symbol and extra bits for a distance 1..32768
const DIST_SYM = new Uint8Array(32769);
const DIST_EXT = new Uint8Array(32769);
for (let s = 0; s < 30; s++) {
  const hi = s === 29 ? 32768 : DIST_BASE[s + 1] - 1;
  for (let v = DIST_BASE[s]; v <= hi; v++) {
    DIST_SYM[v] = s;
    DIST_EXT[v] = DIST_EXTRA[s];
  }
}
// fixed-Huffman lengths (RFC 1951 section 3.2.6)
const FIXED_LIT_LEN = new Int32Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST_LEN = new Int32Array(30).fill(5);

// ---- Adler-32 ----
function adler32(data) {
  let a = 1, b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---- Length-limited Huffman code lengths: package-merge ----
// The optimal length-limited Huffman code, by the package-merge method
// (Larmore & Przytycka; the coin-collector reduction): at each of L levels
// the list holds every symbol (sorted by frequency) plus the packages the
// previous level formed; repeatedly the two lightest items are merged into
// a package for the next level. The n-1 lightest packages of the last level
// are selected, and a symbol's code length is how many times it occurs in
// those packages (counting multiplicity inside a package).
function packageMergeLengths(freq, maxLen) {
  const n = freq.length;
  const lengths = new Int32Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  const m = syms.length;
  if (m === 0) return lengths;
  if (m === 1) { lengths[syms[0]] = 1; return lengths; }
  if (m === 2) { lengths[syms[0]] = 1; lengths[syms[1]] = 1; return lengths; }
  const L = Math.min(maxLen, m - 1);
  const order = syms.slice().sort((a, b) => freq[a] - freq[b] || a - b);
  // Node pool: nodes 0..m-1 are the leaves (in sorted order); packages follow.
  const nodeW = [];
  const nodeL = [];
  const nodeR = [];
  const nodeSym = [];
  for (let i = 0; i < m; i++) {
    nodeW.push(freq[order[i]]);
    nodeL.push(-1);
    nodeR.push(-1);
    nodeSym.push(order[i]);
  }
  let pkgs = []; // package node indices of the previous level, in weight order
  for (let level = 0; level < L; level++) {
    let li = 0;
    let pi = 0;
    const newPkgs = [];
    const nextItem = () => {
      const lw = li < m ? nodeW[li] : Infinity;
      const pw = pi < pkgs.length ? nodeW[pkgs[pi]] : Infinity;
      if (lw === Infinity && pw === Infinity) return -1;
      if (pw < lw) return pkgs[pi++];
      return li++;
    };
    for (;;) {
      const a = nextItem();
      if (a === -1) break;
      const b = nextItem();
      if (b === -1) break; // one item left over: set aside, not packaged
      const idx = nodeW.length;
      nodeW.push(nodeW[a] + nodeW[b]);
      nodeL.push(a);
      nodeR.push(b);
      nodeSym.push(-1);
      newPkgs.push(idx);
    }
    pkgs = newPkgs;
    if (pkgs.length === 0) break;
  }
  // Select the m-1 lightest packages of the last level (already in order).
  const take = Math.min(m - 1, pkgs.length);
  const count = new Int32Array(n);
  for (let k = 0; k < take; k++) {
    const stack = [pkgs[k]];
    while (stack.length > 0) {
      const nd = stack.pop();
      if (nodeSym[nd] >= 0) count[nodeSym[nd]]++;
      else {
        stack.push(nodeL[nd]);
        stack.push(nodeR[nd]);
      }
    }
  }
  for (const s of syms) lengths[s] = count[s] > 0 ? count[s] : 1;
  return lengths;
}

// Validate a length set: every used symbol 1..maxLen, Kraft sum == 1,
// except the single-symbol code (one symbol of length 1), which DEFLATE
// allows as a special case.
function lengthsValid(lengths, maxLen) {
  let used = 0;
  let sum = 0; // in units of 2^-maxLen, using exact integer math
  for (let i = 0; i < lengths.length; i++) {
    const l = lengths[i];
    if (l === 0) continue;
    if (l < 1 || l > maxLen) return false;
    used++;
    sum += 1 << (maxLen - l);
  }
  if (used === 1) return lengths.some((l) => l === 1);
  return sum === 1 << maxLen;
}

// Canonical Huffman codes from lengths; returns bit-reversed codes
// (DEFLATE packs Huffman codes MSB-first, so the stored value is reversed).
function canonicalCodes(lengths) {
  const maxLen = 15;
  const blCount = new Int32Array(maxLen + 1);
  for (let i = 0; i < lengths.length; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  blCount[0] = 0;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Int32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) {
    const len = lengths[i];
    if (len === 0) continue;
    const c = nextCode[len]++;
    // reverse the low `len` bits of c
    let r = 0;
    for (let b = 0; b < len; b++) r = (r << 1) | ((c >> b) & 1);
    codes[i] = r;
  }
  return codes;
}

// ---- Bit writer (LSB-first) ----
class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(Math.max(1024, capacity));
    this.pos = 0;
    this.bitbuf = 0;
    this.bitcnt = 0;
  }
  ensure(n) {
    if (this.pos + n > this.buf.length) {
      const nb = new Uint8Array(Math.max(this.buf.length * 2, this.pos + n));
      nb.set(this.buf.subarray(0, this.pos));
      this.buf = nb;
    }
  }
  write(value, count) {
    // value's low `count` bits; count <= 15, bitcnt <= 7 on entry
    this.bitbuf |= (value & ((1 << count) - 1)) << this.bitcnt;
    this.bitcnt += count;
    while (this.bitcnt >= 8) {
      this.ensure(1);
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  // write a Huffman code given its (already reversed) code value and length
  writeCode(revCode, len) { this.write(revCode, len); }
  align() {
    if (this.bitcnt > 0) {
      this.ensure(1);
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf = 0;
      this.bitcnt = 0;
    }
  }
  bytes() { return this.buf.subarray(0, this.pos); }
}

// ---- Match finding: hash chains, cached per position ----
// For every position i, the longest match (mLen/mDist) and the closest
// match (cLen/cDist: the most recent chain candidate with length >= 3).
const WSIZE = 32768;
const MIN_MATCH = 3;
const MAX_MATCH = 258;
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;

function hash3(d, i) {
  return (((d[i] << 10) ^ (d[i + 1] << 5) ^ d[i + 2]) & HASH_MASK);
}

function findMatches(data, maxChain, opts = {}) {
  const n = data.length;
  const FMAX = opts.fmax ?? 4;
  const goodExit = opts.goodExit ?? true;
  const goodLen = opts.goodLen ?? 32;
  const goodDiv = opts.goodDiv ?? 4;
  const h8Chain = opts.hash8Chain ?? 64;
  const H3_BITS = 16;
  const H3_SIZE = 1 << H3_BITS;
  const H3_MASK = H3_SIZE - 1;
  const H8_BITS = 18;
  const H8_SIZE = 1 << H8_BITS;
  const H8_MASK = H8_SIZE - 1;
  const hash3 = (i) => (((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & H3_MASK);
  const hash8 = (i) => {
    const v1 = (data[i] | (data[i + 1] << 8) | (data[i + 2] << 16) | (data[i + 3] << 24)) | 0;
    const v2 = (data[i + 4] | (data[i + 5] << 8) | (data[i + 6] << 16) | (data[i + 7] << 24)) | 0;
    return ((Math.imul(v1, 0x9e3779b1) ^ Math.imul(v2, 0x85ebca6b)) >>> (32 - H8_BITS)) & H8_MASK;
  };
  const head3 = new Int32Array(H3_SIZE).fill(-1);
  const prev3 = new Int32Array(n);
  const head8 = new Int32Array(H8_SIZE).fill(-1);
  const prev8 = new Int32Array(n);
  const fCnt = new Uint8Array(n);
  const fLen = new Uint16Array(n * FMAX);
  const fDist = new Uint16Array(n * FMAX);
  // candidate (len, dist) pairs collected per position, then reduced to the
  // Pareto frontier (increasing length with increasing distance).
  const candLen = new Uint16Array(512);
  const candDist = new Uint16Array(512);
  const tmpLen = new Uint16Array(40);
  const tmpDist = new Uint16Array(40);
  for (let i = 0; i + 2 < n; i++) {
    const maxLen = Math.min(MAX_MATCH, n - i);
    let ncand = 0;
    // --- 3-byte hash chain: short matches (limit maxChain) ---
    {
      const h = hash3(i);
      let j = head3[h];
      let bestLen = 2;
      let steps = 0;
      let chain = maxChain;
      while (j >= 0 && steps < chain) {
        const dist = i - j;
        if (dist > WSIZE) break;
        if (data[j + bestLen] === data[i + bestLen] && data[j + bestLen - 1] === data[i + bestLen - 1]) {
          let len = 0;
          while (len < maxLen && data[j + len] === data[i + len]) len++;
          if (len > bestLen) {
            bestLen = len;
            if (ncand < 512) { candLen[ncand] = len; candDist[ncand] = dist; ncand++; }
            if (len >= maxLen) break;
            if (goodExit && len >= goodLen) chain = Math.max(8, maxChain / goodDiv | 0);
          }
        }
        j = prev3[j];
        steps++;
      }
      prev3[i] = head3[h];
      head3[h] = i;
    }
    // --- 8-byte hash chain: long matches (limit h8Chain) ---
    if (i + 7 < n) {
      const h = hash8(i);
      let j = head8[h];
      let bestLen = 7;
      let steps = 0;
      while (j >= 0 && steps < h8Chain) {
        const dist = i - j;
        if (dist > WSIZE) break;
        if (data[j + bestLen] === data[i + bestLen] && data[j + bestLen - 1] === data[i + bestLen - 1]) {
          let len = 0;
          while (len < maxLen && data[j + len] === data[i + len]) len++;
          if (len > bestLen) {
            bestLen = len;
            if (ncand < 512) { candLen[ncand] = len; candDist[ncand] = dist; ncand++; }
            if (len >= maxLen) break;
          }
        }
        j = prev8[j];
        steps++;
      }
      prev8[i] = head8[h];
      head8[h] = i;
    }
    // Reduce candidates to the Pareto frontier: sort by distance, keep an
    // entry only when its length beats every closer entry's length.
    // Candidates arrive in increasing distance within each walk; the two
    // walks interleave, so sort the small candidate list by distance.
    if (ncand > 0) {
      // insertion sort by dist (ncand is small)
      for (let a = 1; a < ncand; a++) {
        const l = candLen[a], d = candDist[a];
        let b = a - 1;
        while (b >= 0 && candDist[b] > d) { candLen[b + 1] = candLen[b]; candDist[b + 1] = candDist[b]; b--; }
        candLen[b + 1] = l; candDist[b + 1] = d;
      }
      let fsize = 0;
      let best = 2;
      for (let a = 0; a < ncand; a++) {
        if (candLen[a] > best) {
          best = candLen[a];
          if (fsize < 40) { tmpLen[fsize] = candLen[a]; tmpDist[fsize] = candDist[a]; fsize++; }
        }
      }
      const take = Math.min(fsize, FMAX);
      if (take > 0) {
        fCnt[i] = take;
        if (fsize <= FMAX) {
          for (let k = 0; k < take; k++) { fLen[i * FMAX + k] = tmpLen[k]; fDist[i * FMAX + k] = tmpDist[k]; }
        } else {
          for (let k = 0; k < take; k++) {
            const s = k === take - 1 ? fsize - 1 : Math.round((k * (fsize - 1)) / (take - 1));
            fLen[i * FMAX + k] = tmpLen[s];
            fDist[i * FMAX + k] = tmpDist[s];
          }
        }
      }
    }
  }
  return { fCnt, fLen, fDist, FMAX };
}

// Longest match at i (the frontier's last entry), or 0.
function longestAt(m, i) {
  const c = m.fCnt[i];
  return c === 0 ? 0 : m.fLen[i * m.FMAX + c - 1];
}
function longestDistAt(m, i) {
  const c = m.fCnt[i];
  return c === 0 ? 0 : m.fDist[i * m.FMAX + c - 1];
}

// Greedy lazy matching over [s, e): counts lit/len and dist frequencies.
function greedyFreq(data, m, s, e, freqLit, freqDist) {
  let i = s;
  while (i < e) {
    const len = Math.min(longestAt(m, i), e - i);
    if (len >= 3) {
      const len1 = i + 1 < e ? Math.min(longestAt(m, i + 1), e - (i + 1)) : 0;
      if (len1 > len) { freqLit[data[i]]++; i++; continue; }
      const d = longestDistAt(m, i);
      freqLit[LEN_SYM[len]]++;
      freqDist[DIST_SYM[d]]++;
      i += len;
    } else {
      freqLit[data[i]]++;
      i++;
    }
  }
  freqLit[256]++;
}

// Shortest-path re-parse over [s, e) with the given per-symbol bit costs.
// At each position the frontier's (length, distance) options are tried.
function dpParse(data, m, s, e, litCost, lenCost, distCost) {
  const n = e - s;
  const cost = new Float64Array(n + 1);
  for (let k = 0; k <= n; k++) cost[k] = Infinity;
  cost[0] = 0;
  const parent = new Int32Array(n + 1);
  const pKind = new Int8Array(n + 1); // 0 literal, 1 match
  const pLen = new Uint16Array(n + 1);
  const pDist = new Uint16Array(n + 1);
  for (let k = 0; k < n; k++) {
    const ck = cost[k];
    if (ck === Infinity) continue;
    const i = s + k;
    // literal
    const lc = ck + litCost[data[i]];
    if (lc < cost[k + 1]) {
      cost[k + 1] = lc;
      parent[k + 1] = k;
      pKind[k + 1] = 0;
      pLen[k + 1] = 1;
    }
    // frontier matches
    const fc = m.fCnt[i];
    const base = i * m.FMAX;
    for (let f = 0; f < fc; f++) {
      const la = Math.min(m.fLen[base + f], n - k);
      if (la >= 3) {
        const c = ck + lenCost[la] + distCost[m.fDist[base + f]];
        if (c < cost[k + la]) {
          cost[k + la] = c;
          parent[k + la] = k;
          pKind[k + la] = 1;
          pLen[k + la] = la;
          pDist[k + la] = m.fDist[base + f];
        }
      }
    }
  }
  // Backtrack from n to 0, collecting the sequence in reverse.
  const seqKind = [];
  const seqA = []; // literal byte, or match length
  const seqB = []; // match distance (0 for literals)
  let k = n;
  while (k > 0) {
    const pk = parent[k];
    seqKind.push(pKind[k]);
    if (pKind[k] === 0) {
      seqA.push(data[s + pk]);
      seqB.push(0);
    } else {
      seqA.push(pLen[k]);
      seqB.push(pDist[k]);
    }
    k = pk;
  }
  seqKind.reverse();
  seqA.reverse();
  seqB.reverse();
  return { seqKind, seqA, seqB, cost: cost[n] };
}

// Bit costs of every literal, match length and distance under lengths
// built from (smoothed) frequencies, for one DP pass.
function makeCosts(litLen, distLen) {
  const litCost = new Float64Array(288);
  for (let i = 0; i < 288; i++) litCost[i] = litLen[i] === 0 ? 1e9 : litLen[i];
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) {
    const s = LEN_SYM[l];
    lenCost[l] = (litLen[s] === 0 ? 1e9 : litLen[s]) + LEN_EXT[l];
  }
  const distCost = new Float64Array(WSIZE + 1);
  for (let d = 1; d <= WSIZE; d++) {
    const s = DIST_SYM[d];
    distCost[d] = (distLen[s] === 0 ? 1e9 : distLen[s]) + DIST_EXT[d];
  }
  return { litCost, lenCost, distCost };
}

function seqFrequencies(seq) {
  const freqLit = new Uint32Array(286);
  const freqDist = new Uint32Array(30);
  for (let t = 0; t < seq.seqKind.length; t++) {
    if (seq.seqKind[t] === 0) freqLit[seq.seqA[t]]++;
    else {
      freqLit[LEN_SYM[seq.seqA[t]]]++;
      freqDist[DIST_SYM[seq.seqB[t]]]++;
    }
  }
  freqLit[256]++;
  return { freqLit, freqDist };
}

// ---- Emitting one DEFLATE block ----
// A sequence is emitted either with dynamic Huffman tables or with the
// fixed tables, whichever costs fewer bits.
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// RLE-encode code lengths into (symbol, extra, extraBits) triples.
function rleLengths(lengths, count) {
  const out = [];
  let i = 0;
  while (i < count) {
    const v = lengths[i];
    let run = 1;
    while (i + run < count && lengths[i + run] === v) run++;
    if (v === 0) {
      while (run >= 11) {
        const take = Math.min(run, 138);
        out.push([18, take - 11, 7]);
        i += take;
        run -= take;
      }
      if (run >= 3) {
        out.push([17, run - 3, 3]);
        i += run;
        run = 0;
      }
      while (run > 0) { out.push([0, 0, 0]); i++; run--; }
    } else {
      out.push([v, 0, 0]);
      i++;
      run--;
      while (run >= 3) {
        const take = Math.min(run, 6);
        out.push([16, take - 3, 2]);
        i += take;
        run -= take;
      }
      while (run > 0) { out.push([v, 0, 0]); i++; run--; }
    }
  }
  return out;
}

// Bits for the dynamic header (excluding the BFINAL/BTYPE bits).
function dynamicHeaderBits(litLen, distLen, rle, clLen) {
  let bits = 5 + 5 + 4; // HLIT HDIST HCLEN
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLen[CL_ORDER[k]] > 0) { hclen = k + 1; break; }
  bits += 3 * hclen;
  for (const [s, , eb] of rle) bits += clLen[s] + eb;
  return bits;
}

function symbolBits(seq, litLen, distLen) {
  let bits = 0;
  for (let t = 0; t < seq.seqKind.length; t++) {
    if (seq.seqKind[t] === 0) bits += litLen[seq.seqA[t]];
    else {
      const l = seq.seqA[t];
      bits += litLen[LEN_SYM[l]] + LEN_EXT[l] + distLen[DIST_SYM[seq.seqB[t]]] + DIST_EXT[seq.seqB[t]];
    }
  }
  bits += litLen[256]; // end of block
  return bits;
}

function emitDynamicBlock(w, isFinal, seq, litLen, distLen) {
  const rle = rleLengths(concatLengths(litLen, distLen), litCount(litLen) + distCount(distLen));
  const clFreq = new Uint32Array(19);
  for (const [s] of rle) clFreq[s]++;
  let clLen = packageMergeLengths(clFreq, 7);
  if (!lengthsValid(clLen, 7)) {
    // Fallback: flat 3-bit lengths are not guaranteed valid; use fixed.
    return false;
  }
  const litCodes = canonicalCodes(litLen);
  const distCodes = canonicalCodes(distLen);
  const clCodes = canonicalCodes(clLen);
  let hlit = litCount(litLen);
  let hdist = distCount(distLen);
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLen[CL_ORDER[k]] > 0) { hclen = k + 1; break; }
  w.write(isFinal ? 1 : 0, 1);
  w.write(2, 2); // BTYPE dynamic
  w.write(hlit - 257, 5);
  w.write(hdist - 1, 5);
  w.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.write(clLen[CL_ORDER[k]], 3);
  for (const [s, extra, eb] of rle) {
    w.writeCode(clCodes[s], clLen[s]);
    if (eb > 0) w.write(extra, eb);
  }
  for (let t = 0; t < seq.seqKind.length; t++) {
    if (seq.seqKind[t] === 0) {
      const b = seq.seqA[t];
      w.writeCode(litCodes[b], litLen[b]);
    } else {
      const l = seq.seqA[t];
      const d = seq.seqB[t];
      const ls = LEN_SYM[l];
      w.writeCode(litCodes[ls], litLen[ls]);
      if (LEN_EXT[l] > 0) w.write(l - LEN_BASE[ls - 257], LEN_EXT[l]);
      const ds = DIST_SYM[d];
      w.writeCode(distCodes[ds], distLen[ds]);
      if (DIST_EXT[d] > 0) w.write(d - DIST_BASE[ds], DIST_EXT[d]);
    }
  }
  w.writeCode(litCodes[256], litLen[256]);
  return true;
}

function concatLengths(litLen, distLen) {
  const out = new Int32Array(286 + 30);
  out.set(litLen.subarray(0, 286), 0);
  out.set(distLen.subarray(0, 30), 286);
  return out;
}
function litCount(litLen) {
  let c = 257;
  for (let i = 286; i >= 257; i--) if (litLen[i - 1] > 0) { c = i; break; }
  return c;
}
function distCount(distLen) {
  let c = 1;
  for (let i = 30; i >= 1; i--) if (distLen[i - 1] > 0) { c = i; break; }
  return c;
}

function emitFixedBlock(w, isFinal, seq) {
  const litCodes = canonicalCodes(FIXED_LIT_LEN);
  const distCodes = canonicalCodes(FIXED_DIST_LEN);
  w.write(isFinal ? 1 : 0, 1);
  w.write(1, 2); // BTYPE fixed
  for (let t = 0; t < seq.seqKind.length; t++) {
    if (seq.seqKind[t] === 0) {
      const b = seq.seqA[t];
      w.writeCode(litCodes[b], FIXED_LIT_LEN[b]);
    } else {
      const l = seq.seqA[t];
      const d = seq.seqB[t];
      const ls = LEN_SYM[l];
      w.writeCode(litCodes[ls], FIXED_LIT_LEN[ls]);
      if (LEN_EXT[l] > 0) w.write(l - LEN_BASE[ls - 257], LEN_EXT[l]);
      const ds = DIST_SYM[d];
      w.writeCode(distCodes[ds], 5);
      if (DIST_EXT[d] > 0) w.write(d - DIST_BASE[ds], DIST_EXT[d]);
    }
  }
  w.writeCode(litCodes[256], FIXED_LIT_LEN[256]);
}

// ---- Top level: compress `data` (Uint8Array) to a zlib stream ----
function deflateOptimal(data, opts = {}) {
  const maxChain = opts.maxChain ?? 64;
  const blockSize = opts.blockSize ?? 256 * 1024;
  const dpPasses = opts.dpPasses ?? 2;
  const rowBytes = opts.rowBytes ?? 0; // align blocks to row boundaries when > 0
  const n = data.length;
  if (n === 0) return new Uint8Array([0x78, 0x9c, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01]);
  const m = findMatches(data, maxChain, { fmax: opts.fmax ?? 4, goodExit: opts.goodExit ?? true, hash8Chain: opts.hash8Chain ?? 64, goodLen: opts.goodLen ?? 32, goodDiv: opts.goodDiv ?? 4 });
  const w = new BitWriter(n + 1024);
  // zlib header 0x78 0x9c written raw before the bit stream: reserve by
  // writing the two bytes first, then continuing with bits.
  w.ensure(2);
  w.buf[w.pos++] = 0x78;
  w.buf[w.pos++] = 0x9c;
  let s = 0;
  while (s < n) {
    let e = Math.min(n, s + blockSize);
    if (rowBytes > 0 && e < n) {
      const rows = Math.floor((e - s) / rowBytes);
      e = s + Math.max(1, rows) * rowBytes;
      if (e > n) e = n;
    }
    const isFinal = e >= n;
    // Pass A: greedy frequencies (smoothed lengths for the DP cost model).
    const fLit = new Uint32Array(286);
    const fDist = new Uint32Array(30);
    greedyFreq(data, m, s, e, fLit, fDist);
    // Smooth: every symbol gets a count of 1 so the DP cost model has a
    // finite cost for symbols the greedy pass never used.
    const sLit = new Uint32Array(286);
    const sDist = new Uint32Array(30);
    for (let i = 0; i < 286; i++) sLit[i] = fLit[i] + 1;
    for (let i = 0; i < 30; i++) sDist[i] = fDist[i] + 1;
    let litLen = packageMergeLengths(sLit, 15);
    let distLen = packageMergeLengths(sDist, 15);
    let seq = null;
    for (let pass = 0; pass < dpPasses; pass++) {
      const { litCost, lenCost, distCost } = makeCosts(litLen, distLen);
      seq = dpParse(data, m, s, e, litCost, lenCost, distCost);
      const f = seqFrequencies(seq);
      const sLit2 = new Uint32Array(286);
      const sDist2 = new Uint32Array(30);
      for (let i = 0; i < 286; i++) sLit2[i] = f.freqLit[i] + 1;
      for (let i = 0; i < 30; i++) sDist2[i] = f.freqDist[i] + 1;
      litLen = packageMergeLengths(sLit2, 15);
      distLen = packageMergeLengths(sDist2, 15);
    }
    // Final lengths from the actual emitted sequence (no smoothing).
    const fFinal = seqFrequencies(seq);
    const litLenF = packageMergeLengths(fFinal.freqLit, 15);
    let distLenF = packageMergeLengths(fFinal.freqDist, 15);
    // No matches at all: a single distance code of length 1.
    let anyDist = false;
    for (let i = 0; i < 30; i++) if (fFinal.freqDist[i] > 0) { anyDist = true; break; }
    if (!anyDist) distLenF = Int32Array.of(1);
    const dynOk = lengthsValid(litLenF, 15) && lengthsValid(distLenF, 15);
    let useDynamic = false;
    if (dynOk) {
      const rle = rleLengths(concatLengths(litLenF, distLenF), litCount(litLenF) + distCount(distLenF));
      const clFreq = new Uint32Array(19);
      for (const [sy] of rle) clFreq[sy]++;
      const clLen = packageMergeLengths(clFreq, 7);
      const dynBits = 3 + dynamicHeaderBits(litLenF, distLenF, rle, clLen) + symbolBits(seq, litLenF, distLenF);
      const fixBits = 3 + symbolBits(seq, FIXED_LIT_LEN, FIXED_DIST_LEN);
      useDynamic = dynBits < fixBits && lengthsValid(clLen, 7);
    }
    if (useDynamic) {
      if (!emitDynamicBlock(w, isFinal, seq, litLenF, distLenF)) emitFixedBlock(w, isFinal, seq);
    } else {
      emitFixedBlock(w, isFinal, seq);
    }
    s = e;
  }
  w.align();
  const ad = adler32(data);
  w.ensure(4);
  w.buf[w.pos++] = (ad >>> 24) & 0xff;
  w.buf[w.pos++] = (ad >>> 16) & 0xff;
  w.buf[w.pos++] = (ad >>> 8) & 0xff;
  w.buf[w.pos++] = ad & 0xff;
  return w.bytes();
}


// ============ PNG: CRC32, decode, encode ============

const PNG_SIG = [137, 80, 78, 71, 13, 10, 26, 10];

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
    t[n] = c;
  }
  return t;
})();

function crc32(buf, off, len) {
  let c = 0xFFFFFFFF;
  for (let i = off; i < off + len; i++) c = (CRC_TABLE[(c ^ buf[i]) & 0xFF] ^ (c >>> 8)) | 0;
  return (c ^ 0xFFFFFFFF) >>> 0;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// The image a PNG holds, as RGBA (4 bytes a pixel, rows top to bottom).
// Handles bit depth 8, colour types 0/2/3/4/6, filters 0-4, multiple IDAT.
function decodePng(bytes) {
  if (bytes.length < 8) throw new Error('PNG too short');
  for (let i = 0; i < 8; i++) if (bytes[i] !== PNG_SIG[i]) throw new Error('not a PNG');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let width = 0, height = 0, bitDepth = 0, colourType = 0, interlace = 0;
  let palette = null, trns = null;
  const idat = [];
  while (at < bytes.length) {
    if (at + 12 > bytes.length) throw new Error('truncated chunk');
    const len = view.getUint32(at);
    if (at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = view.getUint32(at + 8);
      height = view.getUint32(at + 12);
      bitDepth = bytes[at + 16];
      colourType = bytes[at + 17];
      interlace = bytes[at + 20];
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
    at += 12 + len;
  }
  if (bitDepth !== 8) throw new Error('bit depth ' + bitDepth + ' not supported');
  if (interlace !== 0) throw new Error('interlaced PNG not supported');
  let total = 0;
  for (const d of idat) total += d.length;
  const comp = new Uint8Array(total);
  let o = 0;
  for (const d of idat) { comp.set(d, o); o += d.length; }
  const raw = inflateSync(comp);
  const bpp = colourType === 0 || colourType === 3 ? 1 : colourType === 2 ? 3 : colourType === 4 ? 2 : 4;
  const stride = width * bpp;
  const rgba = new Uint8Array(width * height * 4);
  let prev = new Uint8Array(stride);
  let cur = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const f = raw[y * (stride + 1)];
    const row = raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1));
    for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev[i];
      const c = i >= bpp ? prev[i - bpp] : 0;
      let v = row[i];
      if (f === 1) v = (v + a) & 255;
      else if (f === 2) v = (v + b) & 255;
      else if (f === 3) v = (v + ((a + b) >> 1)) & 255;
      else if (f === 4) v = (v + paeth(a, b, c)) & 255;
      cur[i] = v;
    }
    const d0 = y * width * 4;
    if (colourType === 6) {
      rgba.set(cur, d0);
    } else if (colourType === 2) {
      for (let x = 0; x < width; x++) {
        rgba[d0 + x * 4] = cur[x * 3];
        rgba[d0 + x * 4 + 1] = cur[x * 3 + 1];
        rgba[d0 + x * 4 + 2] = cur[x * 3 + 2];
        rgba[d0 + x * 4 + 3] = 255;
      }
    } else if (colourType === 0) {
      for (let x = 0; x < width; x++) {
        const g = cur[x];
        rgba[d0 + x * 4] = g;
        rgba[d0 + x * 4 + 1] = g;
        rgba[d0 + x * 4 + 2] = g;
        rgba[d0 + x * 4 + 3] = 255;
      }
    } else if (colourType === 4) {
      for (let x = 0; x < width; x++) {
        const g = cur[x * 2];
        rgba[d0 + x * 4] = g;
        rgba[d0 + x * 4 + 1] = g;
        rgba[d0 + x * 4 + 2] = g;
        rgba[d0 + x * 4 + 3] = cur[x * 2 + 1];
      }
    } else if (colourType === 3) {
      for (let x = 0; x < width; x++) {
        const idx = cur[x];
        rgba[d0 + x * 4] = palette[idx * 3];
        rgba[d0 + x * 4 + 1] = palette[idx * 3 + 1];
        rgba[d0 + x * 4 + 2] = palette[idx * 3 + 2];
        rgba[d0 + x * 4 + 3] = trns && idx < trns.length ? trns[idx] : 255;
      }
    }
    const tmp = prev; prev = cur; cur = tmp;
  }
  // A tRNS key makes the key colour transparent in types 0 and 2.
  if (trns && colourType === 0) {
    const key = trns[1];
    for (let i = 0; i < width * height; i++) if (rgba[i * 4] === key) rgba[i * 4 + 3] = 0;
  } else if (trns && colourType === 2) {
    const kr = trns[1], kg = trns[3], kb = trns[5];
    for (let i = 0; i < width * height; i++) {
      if (rgba[i * 4] === kr && rgba[i * 4 + 1] === kg && rgba[i * 4 + 2] === kb) rgba[i * 4 + 3] = 0;
    }
  }
  return { rgba, width, height };
}

function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const view = new DataView(out.buffer);
  view.setUint32(0, data.length);
  out[4] = type.charCodeAt(0);
  out[5] = type.charCodeAt(1);
  out[6] = type.charCodeAt(2);
  out[7] = type.charCodeAt(3);
  out.set(data, 8);
  view.setUint32(8 + data.length, crc32(out, 4, 4 + data.length));
  return out;
}

function encodePng(width, height, colourType, plte, trns, idat) {
  const ihdr = new Uint8Array(13);
  const v = new DataView(ihdr.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  ihdr[8] = 8;
  ihdr[9] = colourType;
  ihdr[10] = 0;
  ihdr[11] = 0;
  ihdr[12] = 0;
  const parts = [new Uint8Array(PNG_SIG), chunk('IHDR', ihdr)];
  if (plte) parts.push(chunk('PLTE', plte));
  if (trns) parts.push(chunk('tRNS', trns));
  parts.push(chunk('IDAT', idat));
  parts.push(chunk('IEND', new Uint8Array(0)));
  let total = 0;
  for (const p of parts) total += p.length;
  const out = new Uint8Array(total);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}

// ============ Image analysis and forms ============

// Whether every pixel is opaque, whether every pixel is grey, and the
// colours when there are at most 256 (null otherwise).
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true, many = false;
  const counts = new Map();
  for (let i = 0; i < n; i++) {
    const d = i * 4;
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every non-opaque pixel is that exact value
// at alpha 0, and no opaque pixel uses the same value. Null when none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// A palette's entries in the order a trial writes them: the transparent
// ones first (by alpha), then by `order` (count or luminance).
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

// The image's samples in colour type `ct` (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// The forms an image can be written in: palette by count and by luminance
// (unfiltered) when it has at most 256 colours; otherwise one channel form
// (grey, RGB, grey+alpha or RGBA, with a tRNS key when one exists). A grey
// image with at most 256 colours tries both its palette and its channel form.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters: [0] });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 'pairs', 'brute'] });
  return forms;
}

// ============ Filters ============

// Row `cur` (stride samples, bpp a pixel, `prev` the row above or null)
// filtered by `type` into out[0, stride).
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

// The fewest-distinct-pairs heuristic's cost: how many distinct pairs of
// neighbouring bytes a filtered row holds.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

// How many bytes written before a row brute force compresses its trials after.
const BRUTE_CONTEXT = 32768;
// The zlib level brute force weighs a row's trials at.
const BRUTE_LEVEL = 4;

// The raw data of an image of `samples` (height rows of width x bpp
// samples), each row behind its filter byte, by `choice`: a filter type
// (0 to 4) for every row, or 'pairs' or 'brute' (per row, the lower type
// on a tie).
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ============ Screening and compression ============

// The bytes a form's PLTE and tRNS chunks take in its file.
function chunkBytes(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

// The hash-chain depth the optimal-parse encoder uses for filtered data of
// `size` bytes: deeper chains for small images (cheap), shallower for large
// ones (the 60 s wall). Chosen from the data's size alone, never the clock,
// so two runs take the same decisions.
function chainFor(size) {
  if (size <= 1200000) return 2048;
  return 1024;
}

// Compress one image (RGBA) to a PNG: screen every form and filter by zlib
// level 6, then write the winner with the optimal-parse encoder, falling
// back to zlib level 9 when that stream is larger or fails to round-trip.
function compressOne(img) {
  const { rgba, width, height } = img;
  let best = null;
  for (const form of formsOf(rgba)) {
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const zlib = deflateSync(data, { level: 6, memLevel: 9 });
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) best = { form, data, bytes };
    }
  }
  const rowBytes = width * best.form.bpp + 1;
  const chain = chainFor(best.data.length);
  // The 8-byte hash chain costs about a third of the encoder's time for
  // under 1% of its bytes, so it is off: the 3-byte chain alone, at the
  // depth below, finds the matches that matter.
  const mine = deflateOptimal(best.data, { maxChain: chain, hash8Chain: 0, rowBytes, blockSize: 256 * 1024, dpPasses: 2, fmax: 4 });
  let useMine = false;
  try {
    const back = inflateSync(mine);
    useMine = back.length === best.data.length && back.equals(best.data);
  } catch (e) {
    useMine = false;
  }
  const l9 = deflateSync(best.data, { level: 9, memLevel: 9 });
  const idat = useMine && mine.length <= l9.length ? mine : l9;
  return encodePng(width, height, best.form.colourType, best.form.plte, best.form.trns, idat);
}

// ============ Entry point ============

function main() {
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const ids = readdirSync(inDir).filter((d) => existsSync(join(inDir, d, 'image.png'))).sort();
  for (const id of ids) {
    const img = decodePng(readFileSync(join(inDir, id, 'image.png')));
    const out = compressOne(img);
    mkdirSync(join(outDir, id), { recursive: true });
    writeFileSync(join(outDir, id, 'image.png'), out);
  }
}

main();
