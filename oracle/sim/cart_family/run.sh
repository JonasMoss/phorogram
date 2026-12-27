#!/bin/sh
# sh run.sh DIR: all runs, about five minutes. The raw output (about 550 MB) goes to DIR.
set -e
cd "$(dirname "$0")"; D=${1:?directory for the raw output}
g++ -O3 -march=native -std=c++17 -pthread family.cpp -o "$D/family"
R=""; for g in 0.75 0.5 0.375 0.25 0.125 0 -0.125 -0.25 -0.5 -1 -2 -4 mid; do R="$R s:$g a:$g"; done
R="$R s:1 s:-8 a:-8 s:-16 s:lim x:0.5 x:0"
run() { o=$1; shift; "$D/family" "$1" "$2" "$3" "$4" "$D/$o.bin" $5; }
run main 64 64 4000 1 "$R s:1.5 s:2"
run fresh 64 64 4000 2 "$R s:1.5 s:2"
run m16 16 64 4000 3 "$R s:1.5 s:2"
run m256 256 64 1500 4 "$R"
run m1024 1024 64 500 7 "s:0 a:0 s:0.5 a:0.5 s:-0.125 s:-0.5 s:-1 s:-2 s:-4 s:-8 s:lim s:mid a:mid a:-1 a:-4 x:0.5 x:0"
run L90 64 90.5 2000 5 "$R"
run L256 64 256 800 6 "$R"
python3 summary.py "$D"
