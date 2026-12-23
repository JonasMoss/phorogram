#!/bin/bash
# Runs of about a minute each, one core, one after the other. Usage: run_gain.sh program directory
C=$1; cd "$2" || exit 1
run() { $C "$1" 50 "$2" "$3" "$4" "$5" > "g_$1_$3_$4_$5.txt"; }   # r paths seed e N
run 256 256 101 0 16
for s in 111 112 113; do run 1024 86 $s 0 16; done
for s in 121 122 123 124 125 126 127 128 129 130 131 132 133 134 135 136; do run 4096 12 $s 0 16; done
for s in 111 112; do run 1024 86 $s 0 64; done
run 256 256 101 0.2 16
for s in 111 112 113; do run 1024 86 $s 0.2 16; done
for s in 121 122 123 124 125 126 127 128; do run 4096 12 $s 0.2 16; done
