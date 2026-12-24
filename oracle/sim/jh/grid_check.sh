#!/bin/sh
# About a minute on 4 cores. Writes grid_check.csv.gz and prints the table in README.md.
cd "$(dirname "$0")"; T=${1:-/tmp}
g++ -O3 -march=native -std=c++17 grid_check.cpp -o "$T/grid_check" || exit 1
for a in "100 1000" "500 1000" "2000 400" "16000 200" "131072 100" "1048576 24"; do
  for l in 0 1 2 3; do set -- $a
    # The line gets one block, and the exact search of one block is slow on long grids.
    if [ $l -gt 0 ] || [ $1 -le 2000 ]; then echo "$l $1 $2"; fi; done; done |
  xargs -P 4 -L 1 sh -c '"$0" "$1" "$2" "$3" $((1000*$1+7)) > "'"$T"'/gc_$1_$2.csv"' "$T/grid_check"
(echo "law,n,G,rep,free,grid,pinned,r1,r4,r16,k,s,bins"
 for l in 0 1 2 3; do for n in 100 500 2000 16000 131072 1048576; do
   if [ $l -gt 0 ] || [ $n -le 2000 ]; then cat "$T/gc_${l}_$n.csv"; fi; done; done) |
 gzip -9n > grid_check.csv.gz
Rscript grid_check.R
