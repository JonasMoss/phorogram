#!/bin/bash
# Runs of about a minute each, one core, one after the other. Usage: run.sh program directory
C=$1; O=$2; cd "$O" || exit 1
run() { $C "$1" "$2" 50 "$3" "$4" "$5" "c_$1_$4_$5.txt" > "v_$1_$4_$5.txt"; }
for s in 1 2 3 4; do run 4096 64 32 $s 0; done
for s in 11 12 13 14 15 16; do run 16384 4096 8 $s 0; done
for s in 21 22 23 24 25 26 27 28; do run 65536 16384 2 $s 0; done
for s in 31 32; do run 4096 64 32 $s 0.2; done
for s in 41 42 43; do run 16384 4096 8 $s 0.2; done
