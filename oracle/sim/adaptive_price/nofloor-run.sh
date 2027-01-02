#!/bin/sh
set -eu
g++ -std=c++17 -Wall -O3 nofloor.cpp -o /tmp/no_floor_price
echo 'p q n reps seed rule price noFloor se0 limited se1 difference seD'
/tmp/no_floor_price 256 2000 401 .25 .4
/tmp/no_floor_price 256 2000 402 .4 .6
