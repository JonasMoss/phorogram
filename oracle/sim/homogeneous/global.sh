#!/bin/bash
set -eu
out=$(mktemp)
trap 'rm -f "$out"' EXIT
g++ -O3 -std=c++17 -march=native -mprefer-vector-width=512 -fno-math-errno -ffp-contract=off -fopenmp global.cpp -o "$out"
OMP_NUM_THREADS=4 "$out" "$1" "$2"
