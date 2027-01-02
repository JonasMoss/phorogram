#!/bin/bash
# end effect at every price (T=50 against T=200), and more paths for the continuous case
cd "$(dirname "$0")"
P9="0 .001 .003 .01 .03 .1 .3 1 3 9"; P8="0 .01 .03 .1 .3 1 3 9"
( for s in "1 5" "2 7.5" "3 10"; do set -- $s; ./disc $1 64 64 50 1000 320 $2 $P9 > f$1_T50.txt; done
  ./cv 16 200 1 150 > cv16.txt; ./cv 16 50 1000 160 > cvc50.txt; ./cont 16 16 50 1000 160 7 40 4 .1 $P8 > c_T50.txt ) &
( ./cont 16 16 200 51 33 7 40 4 .1 $P8 > c_price2.txt ) & wait
echo ok > run3.done
