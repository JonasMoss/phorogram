#!/bin/bash
# The whole benchmark from a clean checkout. Needs R, g++ and Python 3 with numpy. Fits and samples are the programs of ../budget2.
# OUT is a directory for the samples and raw rows, CORES the number of processes, REPS the draws.
set -eu
cd "$(dirname "$0")"
export OUT=${OUT:-$(mktemp -d)} CORES=${CORES:-4} REPS=${REPS:-500} SEED=${SEED:-20270101}; mkdir -p "$OUT"
g++ -O2 -march=native -std=c++17 ../budget2/fit.cpp -o "$OUT/fit"; "$OUT/fit" check
g++ -O2 -march=native -std=c++17 ../budget2/cap.cpp -o "$OUT/cap"
(cd ../../../splines && LAWS=../oracle/sim/budget3/laws.R Rscript ../oracle/sim/budget2/data.R "$OUT" "$SEED" "$REPS" "$CORES")
for n in 2000 500 100; do for k in $(seq 16); do echo "$k $n"; done; done |
  xargs -P "$CORES" -L1 bash -c '"$OUT/cap" "$OUT" $0 $1 0 > "$OUT/rows_$0_$1.part" && mv "$OUT/rows_$0_$1.part" "$OUT/rows_$0_$1"'
python3 report.py "$OUT"
