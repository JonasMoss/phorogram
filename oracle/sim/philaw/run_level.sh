#!/bin/bash
# Runs for result_level.txt. Two processes at once. Usage: run_level.sh outdir
set -e
D=$(cd "$(dirname "$0")" && pwd); O=$1; mkdir -p "$O"
g++ -O3 -march=native -w -o "$O/level" "$D/level.cpp"
one() {   # e: the exact lines, then a few paths with the literal lines too
  for x in "256 240" "512 150" "1024 100" "2048 55" "4096 28" "8192 16"; do set -- $1 $x
    "$O/level" $2 50 $3 11 $1 1 > "$O/tmp_$1_$2" && mv "$O/tmp_$1_$2" "$O/a_$1_$2.txt"; done
  for x in "256 40" "1024 20" "4096 6" "8192 4"; do set -- $1 $x
    "$O/level" $2 50 $3 12 $1 4 > "$O/tmp_$1_$2" && mv "$O/tmp_$1_$2" "$O/b_$1_$2.txt"; done
}
one 0.05 & one 0.2 & wait
# two paths on a finer mesh for the literal lines
"$O/level" 32768 50 1 13 0.05 4 > "$O/tmp_f13" & "$O/level" 32768 50 1 14 0.05 4 > "$O/tmp_f14" & wait
cat "$O/tmp_f13" "$O/tmp_f14" > "$O/b_0.05_32768.txt"; rm "$O/tmp_f13" "$O/tmp_f14"
