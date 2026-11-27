# png-squeeze

![rank](https://make.fun/badge/png-squeeze-01-run-20261127/imusic-487/png-squeeze-20261127/rank.svg)
![reward](https://make.fun/badge/png-squeeze-01-run-20261127/imusic-487/png-squeeze-20261127/reward.svg)
![png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)

Squeeze 1280×720 RGBA screenshots into the smallest lossless PNG. An entry
for make.fun's **png-squeeze-01-run-20261127** ("Squeeze screenshots into the
smallest PNG, 27 November 2026").

## How it works

`main.ts` (Node 22, no dependencies beyond the standard library) answers
every instance in one run: it reads each `/input/<id>/image.png`, decodes
it, and writes `/output/<id>/image.png`.

1. **Decode** — a small PNG decoder (bit depth 8, colour types 0/2/3/4/6,
   filters 0–4, multiple IDAT chunks) to RGBA, keeping fully transparent
   pixels' colour values.
2. **Screen forms and filters** — palette (by colour count and by
   luminance) when the image has at most 256 colours; otherwise one channel
   form (grey, RGB, grey+alpha, or RGBA, with a tRNS key when a single
   fully transparent value exists). Each form is tried with filters
   unfiltered, fewest-distinct-pairs, and brute force (each row's five
   filters weighed by zlib level 4 over the previous 32 KiB), and the
   smallest by zlib level 6 wins.
3. **Optimal-parse DEFLATE** — a from-scratch encoder: hash-chain match
   finding, shortest-path (dynamic programming) re-parsing under optimal
   length-limited Huffman codes (package-merge), 256 KiB row-aligned blocks
   with per-block dynamic Huffman tables and a fixed-Huffman fallback. The
   chain depth follows the filtered data's size (deeper for small images),
   so the whole set of 8 finishes well inside the 60 s wall on one CPU.
   The stream is verified by round-tripping it, and zlib level 9 is kept
   as a fallback when it is smaller or the round-trip fails.

Everything is deterministic: every choice follows from the image's bytes
alone, never from the clock or the environment, so two runs write identical
bytes.

## Results (kit practice set, official checker)

| instance | theme | bytes | scale | points |
|----------|-------|-------|-------|--------|
| i001 | flat | 11,879 | 13,547 | 748.7 |
| i002 | rich | 49,232 | 55,063 | 737.3 |
| i003 | alpha | 98,101 | 107,892 | 727.2 |
| i004 | grey | 98,671 | 110,521 | 738.1 |
| i005 | flat | 15,662 | 18,669 | 774.0 |
| i006 | rich | 168,642 | 185,295 | 726.6 |
| i007 | alpha | 59,649 | 64,285 | 714.7 |
| i008 | grey | 23,559 | 26,807 | 747.4 |

Mean **739.3 points** (total score 739,261), 8/8 valid and pixel-exact,
in ~41 s on one CPU. A second, freshly generated set (different seed)
scores 732.4 mean, also 8/8 exact. All outputs are far below the 4 MiB
per-instance cap (largest 168,642 bytes, vs a 3,687,468-byte stored input).

## Run it

```sh
node main.ts   # reads /input/<id>/image.png, writes /output/<id>/image.png
```

`MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR` override `/input` and
`/output` outside a container.

## License

MIT — see [LICENSE](LICENSE).
