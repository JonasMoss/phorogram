#!/usr/bin/env bash
# Run from oracle/sim/homogeneous. Overwrites the experiment CSVs here.
set -eu
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
bin=$(mktemp -d)
trap 'rm -f "$bin/knot" "$bin/fixed" "$bin/bounds"; rmdir "$bin"' EXIT
build() { g++ -O3 -march=native -std=c++17 -fopenmp "$@"; }
build knot.cpp -o "$bin/knot"
"$bin/knot" 64 128 160 83458 >knot-around.csv
"$bin/knot" 256 128 256 182329 focus >knot-focus.csv
"$bin/knot" 128 512 96 928302 focus >knot-long.csv
build knot-fixed.cpp -o "$bin/fixed"
"$bin/fixed" >knot-pairs.csv
python3 knot-report.py knot-{around,focus,long,pairs}.csv >knot-summary.csv
secant() {
  local file=$1
  shift
  build "$@" knot-bounds.cpp -o "$bin/bounds"
  "$bin/bounds" >"$file"
  python3 knot-se.py "$file"
}
secant knot-bounds.csv -DSEED=723923
secant knot-fine.csv -DSEED=828393 -DRATE=128 -DREPS=96
secant knot-peaks.csv -DSEED=358112 -DREFINE=32
secant knot-holdout.csv -DSEED=136823 -DRATE=128 -DREFINE=32 -DHOLDOUT -DREPS=160
