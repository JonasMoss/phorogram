#!/bin/sh
set -eu
g++ -O3 -Wall -std=c++17 mirror.cpp -o /tmp/cart_mirror
echo "p length delta reps seed price risk se"
i=0
for d in .125 1; do
 for h in 24 96 384 1536 6144; do
   i=$((i+1))
   /tmp/cart_mirror .4 "$h" "$d" "$(( 1800000 / h ))" "$((405+i))"
 done
done
