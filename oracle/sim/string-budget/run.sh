#!/bin/sh
# Run from this folder: sh run.sh. Seven runs of at most about a minute each on one core. Then python3 report.py (needs numpy).
# The seeds are fixed. The digits can depend on the C++ library.
set -e
D=$(mktemp -d)
g++ -O3 -march=native -ffast-math -fopenmp-simd -o $D/local local.cpp
g++ -O3 -march=native -fno-math-errno -fno-trapping-math -ffp-contract=off -fopenmp-simd -o $D/sample sample.cpp
{ for i in $(seq 1 60); do $D/local 4096 1000 $i 64; done
  for r in 32 128; do for i in $(seq 1 12); do $D/local 4096 1000 $i $r; done; done
  for i in $(seq 1 6); do $D/local 4096 1000 $i 256; done; } > local.txt
{ for c in 1 0.5; do $D/sample 10000 $c 1 400 64; $D/sample 100000 $c 1 100 64; $D/sample 1000000 $c 1 60 0; done; } > sample.txt
rm -r $D
