#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cores=${CORES:-4}
tmp=$(mktemp -d)
printf 'Temporary samples in %s\n' "$tmp"
cc -O3 -fPIC -shared -std=c99 runs.c -o _runs.so -lm
cc -O3 -fPIC -shared -std=gnu11 -fopenmp-simd reference.c -o _reference.so -lm
python3 -m unittest -v
(cd ../../../../splines && Rscript --vanilla ../oracle/sim/pseudo_regular/practical/samples.R "$tmp" 500 541923  "$cores")
python3 benchmark.py "$tmp" "$cores" draws.csv.gz
