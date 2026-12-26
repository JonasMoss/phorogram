#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cores=${CORES:-4}
tmp=$(mktemp -d)
printf 'Follow-up samples in %s\n' "$tmp"
cc -O3 -fPIC -shared -std=c99 runs.c -o _runs.so -lm
cc -O3 -fPIC -shared -std=gnu11 -fopenmp-simd reference.c -o _reference.so -lm
(cd ../../../../splines && Rscript --vanilla ../oracle/sim/pseudo_regular/practical/samples.R "$tmp" 200 846371 "$cores")
python3 followup.py "$tmp" "$cores"
