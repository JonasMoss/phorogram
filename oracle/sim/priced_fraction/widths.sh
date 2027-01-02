#!/bin/sh
set -eu
g++ -O3 -std=c++17 -Wall -DWIDTH_STUDY risk.cpp -o /tmp/width-risk
echo "delta zero two four six"
i=0
for delta in 0.05 0.075 0.1 0.15 0.2 0.3 0.4 0.5 0.6 0.7 0.8 0.9 1 1.1 1.2 1.4 1.6 1.8 2; do
  i=$((i+1))
  cutoff=$(awk -v d="$delta" 'BEGIN{print d/0.4}')
  /tmp/width-risk .4 20 "$cutoff" 50000 "$((140+i))" | awk -v d="$delta" 'BEGIN{printf "%s", d} {printf " %s", $7} END{print ""}'
done
