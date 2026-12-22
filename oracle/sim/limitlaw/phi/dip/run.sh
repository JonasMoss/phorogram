#!/bin/bash
# lattice 50,100,200 then 400; same length per repetition
for c in "50 16 24" "100 17 24" "200 18 24" "400 19 12"; do set -- $c
 for k in 1 2 3 4; do OMP_NUM_THREADS=1 ./phi_lattice $1 $2 $3 $((100+k)) 8 0 .03 .1 .3 1 3 10 > lat_$1_$k.txt & done; wait; echo done $1 $(date +%T); done
