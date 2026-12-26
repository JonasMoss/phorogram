#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
for src in ratio endpoints test_ratio; do
    g++ -std=c++17 -Wall -O3 -march=native "$src.cpp" -o "$tmp/$src"
done
"$tmp/test_ratio"
for j in 0 1 2; do
    "$tmp/ratio" 14 150 $((10000+1000*j)) 120 12 2 > "$tmp/main$j" &
    pids[$j]=$!
done
for pid in "${pids[@]}"; do wait "$pid"; done
for j in 0 1 2 3; do
    "$tmp/ratio" 20 16 $((50000+1000*j)) 80 12 2 > "$tmp/fine$j" &
    pids[$j]=$!
done
for pid in "${pids[@]}"; do wait "$pid"; done
"$tmp/endpoints" > "$tmp/ends.dat"
cat "$tmp"/main? > ratio_main.dat
cat "$tmp"/fine? > ratio_fine.dat
cp "$tmp/ends.dat" ratio_ends.dat
MPLCONFIGDIR="$tmp" OPENBLAS_NUM_THREADS=1 python3 ratio_summary.py > ratio_summary.txt
cat ratio_summary.txt
