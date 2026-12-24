#!/bin/bash
# cap.txt. NEW and OLD are the OUT directories of run.sh here and in ../budget.
set -eu
cd "$(dirname "$0")"; export NEW OLD T=$(mktemp -d)
g++ -O2 -march=native -std=c++17 cap.cpp -o "$T/cap"
for n in 2000 500; do for k in $(seq 16); do echo "$NEW $k $n 0 new"; done; for k in 1 2 3 4 6 7 8 9 11 12 13 14; do echo "$OLD $k $n 1 old"; done; done |
  xargs -P "${CORES:-4}" -L1 bash -c '"$T/cap" $0 $1 $2 $3 > "$T/$4_$1_$2"'
python3 cap.py "$T" > cap.txt
