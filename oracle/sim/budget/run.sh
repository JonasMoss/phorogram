#!/bin/bash
# The whole benchmark of README.md from a clean checkout: checks, samples, fits, tables, plots.
# Needs R, g++, Python 3 with numpy and matplotlib, and RESEARCH_DIR (a checkout of JonasMoss/research).
# OUT is a directory for the samples and raw rows (1 GB), CORES the number of processes, REPS the draws.
set -eu
cd "$(dirname "$0")"; here=$PWD
export OUT=${OUT:-$(mktemp -d)} CORES=${CORES:-4} REPS=${REPS:-500} PYTHONDONTWRITEBYTECODE=1
: "${RESEARCH_DIR:?}"; export RESEARCH_DIR; mkdir -p "$OUT"
[ "$(git hash-object "$RESEARCH_DIR/nonparametrics/semigroup-kde/code/r-package/R/jones_henderson.R")" = cf5e29cab510039f8e89d24c2dab8ba5f249a105 ]
g++ -O2 -march=native -std=c++17 slopes.cpp -o "$OUT/slopes"
g++ -O3 -march=native -std=c++17 width_fast.cpp -o "$OUT/width"
export WIDTH_SOLVER=$OUT/width
"$OUT/slopes" check
(cd ../penalized && python3 check_width.py)
laws="1 2 3 4 6 7 8 9 11 12 13 14 101 102 103 104"
(cd ../../../splines && Rscript ../oracle/sim/budget/data.R "$OUT" 20261010 "$REPS" "${laws// /,}" 100,500,2000 "$CORES")
# one line per job: the quick ones and lambda = 1 first
{ for n in 100 500 2000; do for k in $laws; do echo "slopes $k $n 3"; for l in 0.5 1 2; do echo "native $k $n $l"; done; done; done
  for l in 1 0.5 2; do for n in 2000 500 100; do for k in $laws; do echo "common $k $n $l"; done; done; done; } > "$OUT/jobs"
job() { f=$OUT/rows_$1_$2_$3_$4; [ -e "$f" ] && return
  case $1 in slopes) "$OUT/slopes" "$OUT" "$2" "$3" "$4";; common) python3 residual.py "$OUT" "$2" "$3" "$4";;
             native) python3 residual.py "$OUT" "$2" "$3" "$4" native;; esac > "$f.part" && mv "$f.part" "$f"; }
export -f job
xargs -P "$CORES" -L1 bash -c 'job "$@"' _ < "$OUT/jobs"
python3 report.py "$OUT"
python3 plot.py
python3 fits.py "$OUT"
