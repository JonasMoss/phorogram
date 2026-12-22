#!/bin/bash
# fresh-seed test of Phi(0.1) against Phi(0), same points in both arms: bash confirm.sh [threads]; then python3 confirm.py
cd "$(dirname "$0")"; export OMP_NUM_THREADS=${1:-3} CAP=.5 W0=.2; mkdir -p out2
for s in 0 .1; do ./phi_run local $s 300 40 150 777 > out2/$s-300.csv; ./phi_run local $s 1000 40 120 777 > out2/$s-1000.csv; done; echo done
