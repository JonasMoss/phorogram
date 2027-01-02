#!/bin/bash
# sensitivity: beam width K, box, and length T; disc on the same paths as cont
cd "$(dirname "$0")"
( for s in "1 5" "2 7.5" "3 10"; do set -- $s; for T in 25 50; do ./disc $1 64 64 $T 1000 $((16000/T)) $2 0; done; done > t_disc.txt
  ./cv 64 25 1000 640 > cvT25.txt; ./cv 64 50 1000 320 > cvT50.txt; ./cv 16 25 1000 320 > cvc25.txt
  ./disc 2 16 16 200 1 50 7.5 0 .01 .03 .1 .3 1 3 9 > d2_16.txt
  ./cont 16 16 25 1000 320 7 40 4 .1 0 > c_T25.txt ) &
( ./cont 8 8 100 1 8 7 40 4 .1 0 .1 1 > c_K.txt; ./cont 8 8 100 1 8 7 160 4 .1 0 .1 1 >> c_K.txt; ./cont 8 8 100 1 8 7 640 6 .07 0 .1 1 >> c_K.txt
  ./cont 16 16 200 1 20 7 160 4 .1 0 .1 1 > c_K16.txt; ./cont 64 .5 100 1 6 7 120 4 .1 0 > c_grid160.txt ) & wait
