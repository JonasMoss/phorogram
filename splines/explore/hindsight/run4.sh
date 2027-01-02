#!/bin/bash
# coarse lists of allowed knots, many paths (T=200)
cd "$(dirname "$0")"
./disc 1 16 .25 200 5000 400 5 0 > g1.txt; ./disc 2 16 .25 200 5000 400 7.5 0 > g2.txt; ./disc 3 16 .25 200 5000 400 10 0 > g3.txt
./cont 8 .25 200 5000 60 8 60 4 .1 0 > gc.txt
