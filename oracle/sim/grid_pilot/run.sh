#!/bin/bash
# Usage: ./run.sh > ratio.txt   (a few minutes on four cores)
cd "$(dirname "$0")"; B=$(mktemp -d); export B
g++ -O3 -march=native -o "$B/ratio" ratio.cpp
xargs -P4 -L1 bash -c 'c=$(python3 -c "n=$0;print(*[round((k/n**.4)**(1/3),4) for k in (5,50,500)])"); "$B/ratio" $0 $1 $2 7 $c' < jobs.txt | sort
rm -r "$B"
