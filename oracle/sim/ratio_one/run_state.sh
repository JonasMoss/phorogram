#!/bin/bash
# The runs of notes/wip/no-jump.md, section 7. About an hour on four cores.
cd "$(dirname "$0")"; B=$(mktemp -d); F="-O3 -march=native -ffast-math -w"
g++ $F -o $B/state state.cpp; g++ $F -o $B/block block.cpp; g++ $F -o $B/forget forget.cpp
$B/state 32 1 1500 1 20 > $B/s32; for i in 2000 3000; do $B/state 64 1 220 $i 20 > $B/s64_$i & done; wait
python3 state_table.py $B/s32; python3 state_table.py $B/s64_*; $B/forget 32 1 6000 10000 20
for a in "4 8000" "8 8000" "16 8000" "32 2500" "64 500"; do $B/block $a 1 30 .7 2> /dev/null; done
for i in 1 2 3 4; do $B/block 128 60 ${i}0000 30 .7 2> $B/r_$i > /dev/null & done; wait
cat $B/r_* | python3 -c "import sys,numpy as np; a=[float(x) for x in sys.stdin]; print('s=128',len(a),np.quantile(a,[.5,.9,.95,.99]))"
rm -r $B
