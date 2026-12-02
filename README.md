# nonogram-prop-probe

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver built for the [nonogram-solver-01-run-20261202 bounty on make.fun](https://make.fun/bounty/nonogram-solver-01-run-20261202).

`main.ts` (Node 22, no dependencies) answers all 10 instances of a set in one
run: it reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt`
(`#` filled, `.` empty, one line per row). The solver combines:

- exact line solving — a dynamic program over block placements that finds
  every cell a line forces (and detects contradictions);
- probing — every unknown cell tried both ways, with the intersection of the
  two conditional propagations; run to a fixed point;
- backtracking search with probing at every node, and a row-by-row
  construction pass that samples whole-line placements.

Work is budgeted by counts (probes, search nodes), never by the wall clock,
so two executions write byte-identical answers. On the practice set it solves
6 of 10 instances (score 600,000) in about 21 seconds of the 60-second wall.

## Run it

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=path/to/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
