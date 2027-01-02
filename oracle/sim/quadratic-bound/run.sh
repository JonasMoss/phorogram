#!/bin/sh
# One process, a few minutes. Writes output.txt.
cd "$(dirname "$0")"; b=${TMPDIR:-/tmp}/quadratic-bound-check; g++ -O3 -march=native -o "$b" check.cpp
{ "$b" I 64 2000 1; "$b" F 20000 2
  for T in 4 8 16 32; do "$b" C 16 $T 40000 3 0; done; "$b" C 16 16 40000 4 0.2
  "$b" L 32 24 10000 5 0; "$b" L 32 24 10000 6 0.2
  for T in 1 1.5 2 3 4 6 8 16 32; do "$b" X 32 $T 20000 7 0.02 -0.02 0.05 -0.05 0.2 -0.2; done
  "$b" X 64 1 20000 8 0.02 -0.02 0.05 -0.05 0.2 -0.2; "$b" X 128 1 20000 8 0.02 -0.02 0.05 -0.05 0.2 -0.2
  "$b" X 128 8 4000 9 0.02 -0.02 0.05 -0.05 0.2 -0.2; } | tee output.txt
