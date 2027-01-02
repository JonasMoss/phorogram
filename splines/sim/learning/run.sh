#!/bin/sh
# Compiles learn.cpp, runs all cases four at a time in a temporary folder (about two minutes), and writes table.txt.
cd "$(dirname "$0")"; H=$PWD; D=$(mktemp -d); g++ -O3 -march=native -o "$D/learn" learn.cpp; cd "$D"
for s in 1 2; do for k in 0 1 2 3; do echo "$s $k 1000000 1200 10 1
$s $k 1000000 1200 10 2
$s $k 100000 800 100 1
$s $k 10000 600 200 1
$s $k 1000 400 300 1"; done; done | xargs -P4 -L1 sh -c './learn $0 $1 $2 $3 $4 $5 > $0_$1_$2_$5.txt'
python3 "$H/table.py" *_*.txt > "$H/table.txt"; rm -r "$D"
