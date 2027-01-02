#!/bin/sh
# Everything in oracle/notes/string-optimality.md. One core except for game.py, seeds fixed, each program run takes about a minute or less, mesh.py makes many of them (8 minutes).
# Usage: sh run.sh [directory for the programs]
cd "$(dirname "$0")"; B=${1:-$(mktemp -d)}; F="-O3 -march=native -ffast-math -std=c++17"
for p in local bayes worst robust; do g++ $F $p.cpp -o "$B/so_$p"; done
{ echo "m,L,runs,truth,a,rule,loss,se,bins"
  for m in 32 64 128; do "$B/so_local" $m 420 $((9600/m)) $((40+m)) 0 1 ospkw; done; } > line.csv
{ echo "m,L,runs,truth,a,rule,loss,se,bins"; "$B/so_local" 32 220 40 8 0 1 mio; } > increasing.csv
{ echo "m,L,runs,truth,a,rule,loss,se,bins"
  for a in 0.5 1 1.5 2 2.5 3 3.5 4 6; do "$B/so_local" 64 420 60 7 1 $a okw; done
  for a in 1 2 3; do "$B/so_local" 64 420 60 8 2 $a okw; done; } > stairs.csv
{ echo "m,L,runs,a,s,c,any,any_se,hist,hist_se,string,string_se"
  for p in "2 1" "2.5 2" "2.75 3" "3 4" "3 6"; do "$B/so_bayes" 64 420 120 11 $p 1; done
  for m in 32 128 256; do "$B/so_bayes" $m 420 $((16000/m)) $((50+m)) 2.75 3 1; done
  for m in 32 128 256; do "$B/so_bayes" $m 420 $((16000/m)) $((50+m)) 2 1 1; done; } > bayes.csv
{ echo "m,L,P,K,loss,se,jumps"
  for c in "2 8" "3 12" "4 16" "6 12"; do "$B/so_worst" 16 20000 $c 2000 3; done; } > worst.csv
{ echo "m,L,runs,mu,d,q,a,smooth,smooth_se,hist,hist_se,string,string_se"
  "$B/so_robust" 64 420 40 3 2.5 0.25 4 0 1 2 2.5 3 3.5 4 5 6 10 20; } > robust.csv
python3 twopoint.py > twopoint.txt
g++ $F -fopenmp game.cpp -o game && python3 game.py final > game.txt   # all cores. game.py learn finds such a law, game.py check tests the program
python3 mesh.py "$B/so_bayes" > mesh.txt
