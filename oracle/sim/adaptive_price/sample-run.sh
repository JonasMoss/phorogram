#!/bin/sh
set -eu
g++ -std=c++17 -Wall -O3 samples.cpp -o /tmp/samples_price
echo 'p q n floor reps seed price global seG cart seC difference seD'
i=0
for pair in '.25 .4' '.4 .6'; do
  for n in 4096 32768; do
    for d in .25 1; do
      i=$((i+1))
      /tmp/samples_price "$n" "$d" 1200 "$((901+i))" $pair
    done
  done
done
