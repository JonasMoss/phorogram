#!/bin/bash
# The runs of notes/wip/sample-to-limit.md, section 8. Four cores, about seven minutes.
cd "$(dirname "$0")"; B=$(mktemp -d)
g++ -O3 -march=native -ffast-math -o $B/lp lattice_price.cpp; g++ -O3 -march=native -ffast-math -o $B/td tube_density.cpp
$B/lp 0.1 60 2000 11 >$B/1 & $B/lp 0.03 60 1000 12 >$B/2 & $B/lp 0.01 60 400 13 >$B/3 & $B/lp 0.003 60 60 14 >$B/4 & wait
$B/td 0.01 40 4000 21 >$B/5 & $B/td 0.003 40 1200 22 >$B/6 & (for i in 1 2; do $B/td 0.001 40 250 3$i; done) >$B/7 & (for i in 1 2; do $B/td 0.0003 30 25 4$i; done) >$B/8 & wait
cat $B/[1-8]; rm -r $B
