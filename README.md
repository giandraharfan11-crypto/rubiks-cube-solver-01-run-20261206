# Rubik's Cube Solver — make.fun bounty rubiks-cube-solver-01-run-20261206

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/giandraharfan11-crypto/rubiks-cube-solver-01-run-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/giandraharfan11-crypto/rubiks-cube-solver-01-run-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

An original two-phase Rubik's Cube solver (Kociemba's algorithm, written from the
competition spec) for the [make.fun bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206).
One program answers all 10 instances of a set in a single run: it reads each
`cube.txt` (54-letter facelet string) under `/input/<id>/` and writes a short
move string to `/output/<id>/solution.txt`.

## How it works

- Phase 1 reaches the subgroup G1 (corners oriented, edges oriented, UD-slice
  edges in the slice) with any of the 18 moves; phase 2 solves inside G1 with
  U/D quarter turns and R2/L2/F2/B2 half turns only.
- Coordinates are pruned by combined tables built once at startup by
  breadth-first search: (slice, flip) and (slice, twist) for phase 1,
  (corner perm, slice perm) and (edge perm, slice perm) for phase 2.
- The search is staged by total move count (19, 20, 21, 22, 24, 30) with a
  per-attempt node cap, so one hard prefix cannot eat the budget.
- Every budget is a node count, never the wall clock: two executions write the
  same bytes. Node 22, stdlib only, no network, no clock, no randomness.

## Results (practice set)

- Score **653,188** (10/10 answered), average 20.0 moves per cube.
- Runtime about 3.3 s per run on the practice set (wall budget is 60 s).

## Run it

```sh
node main.ts
```

Locally, point it at a set with `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR`:

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Referral

Built with make.fun — [join with my referral link](https://make.fun/r/6neab42c).
