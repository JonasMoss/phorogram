#!/bin/sh
set -eu
g++ -std=c++17 -Wall -O3 compare.cpp -o /tmp/compare_price
echo 'p q L floor reps seed price global seG cart seC difference seD advantage seA leavesG seLG leavesC seLC'
i=0
for pair in '.25 .4' '.4 .6'; do
  for L in 12 24; do
    for d in .25 .5 1 1.5; do
      i=$((i+1))
      /tmp/compare_price "$L" "$d" 8000 "$((451+i))" $pair
    done
  done
done
