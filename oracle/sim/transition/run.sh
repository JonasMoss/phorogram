#!/bin/bash
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
export MPLCONFIGDIR="$tmp"
g++ -std=c++17 -O3 -fopenmp transition.cpp -o "$tmp/dp"
g++ -std=c++17 -O3 -fopenmp -DPRECISE transition.cpp -o "$tmp/precise"
"$tmp/dp" 24 15 0 > "$tmp/small"
"$tmp/precise" 128 10 0 > "$tmp/check128"
"$tmp/dp" 128 400 0 > "$tmp/r128"
"$tmp/dp" 128 160 2 2 > "$tmp/e128"
"$tmp/dp" 256 180 -2 > "$tmp/r256"
"$tmp/dp" 256 100 0 0 > "$tmp/e256"
"$tmp/dp" 512 80 -4 > "$tmp/r512"
"$tmp/dp" 256 180 -4 -10 match > "$tmp/m256"
"$tmp/dp" 512 80 -4 -10 match > "$tmp/m512"
"$tmp/dp" 512 600 -8 -8 control 80 > "$tmp/control"
"$tmp/dp" 512 600 -8 -8 match 80 > "$tmp/confirm"
python3 analyze.py "$tmp"
