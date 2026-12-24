#!/bin/bash
# Second survey, one core: n=16384 (cap 4 n^{2/3}), then the lattice problem for small u.
# The gamma=1.556 run was stopped by hand after 2 samples (time).
out=survey2_raw.txt
n=16384
for spec in "0.889 25" "1.111 25" "1.333 25" "1.556 6"; do
  set -- $spec; gam=$1; reps=$2
  G=$(python3 -c "print(int(round($n**$gam)))")
  echo "## n=$n gamma=$gam G=$G reps=$reps" >> $out
  ./finegrid $n $G $reps $((n*7+G)) 2 4 >> $out
done
for u in 0.03 0.011 0.005; do
  ./lattice $u 1000000 3 $((1000*$(python3 -c "print(int(1/$u))"))) 6 >> lattice_raw.txt
done
