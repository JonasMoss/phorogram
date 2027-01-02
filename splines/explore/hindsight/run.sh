#!/bin/bash
# all runs, two at a time
cd "$(dirname "$0")"
P="0 .001 .003 .01 .03 .06 .1 .2 .3 .5 .7 1 1.5 2 3 4 6 9"
( ./disc 1 64 64 200 1 160 5 $P > d1_price.txt; ./disc 2 64 64 200 1 160 7.5 $P > d2_price.txt; ./disc 3 64 64 200 1 120 10 $P > d3_price.txt
  ./cv 64 200 1 160 > cv64.txt; ./cv 1024 200 1 12 > cv1024.txt; ./cv 16 200 1 80 > cv16.txt
  ./disc 2 1024 .25 200 1 12 7.5 0 1e-5 .03 > d2_grid.txt; ./disc 3 512 .25 200 1 12 10 0 1e-5 .03 > d3_grid.txt; ./disc 1 1024 .25 200 1 12 5 0 1e-5 .03 > d1_grid.txt ) &
( ./cont 16 16 200 1 50 7 40 4 .1 0 .01 .03 .1 .3 1 3 9 > c_price.txt; ./cont 64 .5 100 1 12 7 40 4 .1 0 > c_grid.txt ) & wait
for s in "1 5" "2 7.5" "3 10"; do set -- $s; ./disc $1 256 64 200 1 40 $2 0 .001 .003 .01 .03 .1 .3 .6 1 3 9 > e$1_price.txt; done; ./cv 256 200 1 40 > cv256.txt
