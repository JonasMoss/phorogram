#!/bin/bash
# The runs of notes/ratio-one.md, section 6. One core, about half an hour.
cd "$(dirname "$0")"; B=$(mktemp -d)
g++ -O3 -march=native -ffast-math -o $B/limit limit.cpp; g++ -O3 -march=native -o $B/forced forced.cpp
g++ -O3 -march=native -o $B/ratio ../grid_pilot/ratio.cpp
$B/limit 64 1 600 1000 20 0 1024 > $B/p_64; $B/limit 128 1 240 2000 20 0 4096 > $B/p_128
$B/limit 256 1 100 3000 20 0 16384 > $B/p_256; $B/limit 512 1 14 4000 20 0 65536 > $B/p_512
$B/limit 64 1 600 1000 20 1 1024 > $B/s_64
python3 analyse.py $B/p_64 $B/p_128 $B/p_256 $B/p_512; python3 merge.py $B/s_64
for a in ".002 4 7 40 .004 .01 .02 8 1" ".005 3 9 25 .02 .02 .02 20 3" ".005 2 7 12 .05 .02 .02 20 4" ".005 2.5 8 16 .02 .02 .02 20 4" ".01 4 12 40 .02 .02 .05 10 4" ".01 4 12 40 .3 .02 .05 10 4" ".01 3 12 30 1 .02 .05 10 4"; do $B/forced $a; done
for x in "8618 20" "34470 20" "137880 5"; do $B/ratio 1e10 $x 7 0.07937 0.171 0.3684 0.7937; done
rm -r $B
