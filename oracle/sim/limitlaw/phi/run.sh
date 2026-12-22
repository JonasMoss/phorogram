#!/bin/bash
# all runs: bash run.sh [threads] [regex to select cells]; one file per cell in out/, about 45 minutes on 3 threads
cd "$(dirname "$0")"; export OMP_NUM_THREADS=${1:-3}; mkdir -p out
g++ -O3 -march=native -ffast-math -fopenmp phi.cpp -o phi_run || exit 1
only=${2:-.}; c(){ [[ "local $*" =~ $only ]] || return; # s N L reps [both]
  if [ $2 -gt 300 ]; then export CAP=.5 W0=.2; else export CAP=.25 W0=.5; fi
  ./phi_run local $1 $2 $3 $4 101 $5 > out/local_$1_$2.csv; echo "$(date +%T) local $*"; }
d(){ [[ "$*" =~ $only ]] || return; export CAP=.5 W0=.2; ./phi_run $1 $2 $3 $4 $5 202 both > out/$1_$2_$3_$4.csv; echo "$(date +%T) $*"; }
# real densities: name par n b reps
d sq .3 20000 .05 100;  d sq .3 20000 .02 60;  d sq .3 100000 .05 30
d linear 0 20000 .05 100; d beta22 0 20000 .03 80; d beta22 0 20000 .06 120
d uniform 0 20000 .05 100
d normal 0 20000 .1 60; d normal 0 20000 .25 120
# finite-b check: same s(x) profile as normal n=20000 b=.25
d normal 0 2500 .5 240; d normal 0 160000 .125 50
# local model
c 1000 100 20 100 both; c 1000 300 20 70 both; c 1000 1000 20 50 both; c 1000 3000 20 30 both; c 1000 10000 20 15 both; c 1000 30000 14 9 both
c 100 100 20 200 both;  c 100 300 20 130 both; c 100 1000 20 100 both; c 100 3000 20 60 both; c 100 10000 20 20 both
c 10 30 40 120 both; c 10 100 40 120 both; c 10 300 40 80 both; c 10 1000 40 60 both; c 10 3000 40 30 both; c 10 10000 40 9 both
c 0 30 40 250; c 0 100 40 200; c 0 300 40 120; c 0 1000 40 120; c 0 3000 40 51; c 0 10000 40 21
c 1 30 40 200 both; c 1 100 40 150 both; c 1 300 40 90 both; c 1 1000 40 75 both; c 1 3000 40 36 both; c 1 10000 40 10 both
c .1 100 40 90; c .1 300 40 60; c .1 1000 40 45; c .1 3000 40 20
echo done
