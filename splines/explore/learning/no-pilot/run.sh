#!/bin/bash
# Runs own.cpp one after another on one core, about two minutes in all. Output: raw lines in $1.
set -e; d=$(dirname "$0"); b=$(mktemp); g++ -O2 -std=c++20 -o $b $d/own.cpp
for s in 1 2;do for k in 0 1;do for x in "1000 384 100" "10000 384 60" "100000 768 20" "1000000 768 10";do $b $s $k $x 7;done;done;done >$1
