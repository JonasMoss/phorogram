#!/bin/bash
# Survey of m/J along G = n^gamma, one core. Output to survey_raw.txt
# Stopped by hand during n=4096, gamma=1.778 (5 samples); n=16384 was run by survey2.sh instead.
out=survey_raw.txt
for n in 256 1024 4096 16384; do
 for gam in 0.889 1.111 1.333 1.556 1.778; do
  G=$(python3 -c "print(int(round($n**$gam)))")
  reps=$(python3 -c "print({256:200,1024:80,4096:30,16384:12}[$n])")
  echo "## n=$n gamma=$gam G=$G reps=$reps" >> $out
  ./finegrid $n $G $reps $((n*7+G)) 2 2.5 >> $out
 done
done
