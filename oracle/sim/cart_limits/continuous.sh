#!/bin/sh
set -eu
g++ -std=c++17 -O3 -Wall continuous.cpp -o /tmp/cart_real
echo 'n reps seed delta oracle seO stop seS oracleBins seBins'
/tmp/cart_real 4096 600 53
/tmp/cart_real 32768 250 54
