#!/bin/sh
# All settings of the study, about two minutes on four cores. sh oracle/sim/pools/run.sh
# sh oracle/sim/pools/run.sh confirm: new samples for a pool that was chosen after the first run, only confirm.csv.gz
O=pools; A=; [ "$1" = confirm ] && O=confirm && A=9
cd "$(dirname "$0")" && gcc -O3 -march=native -o /tmp/pools_$$ pools.c -lm && T=$(mktemp -d)
for n in "32000 60 303" "4000 200 202" "500 400 101"; do for d in wave chirp bump two tent step expo beta; do echo "$d $n"; done; done |
  xargs -P 4 -L 1 sh -c '/tmp/pools_'$$' $0 $1 $2 '$A'$3 > '$T'/$0_$1.csv'
(printf 'density,n,rep,G,menu,oracle,grid_oracle'; for f in spline cosine legendre regular gauss bernstein allcos allgauss; do printf ",$f.cv,$f.level,$f.loss"; done; echo; cat $T/*.csv) | gzip -9n > $O.csv.gz
[ $O = confirm ] && rm -r $T /tmp/pools_$$ && exit
H=$(zcat pools.csv.gz | head -1)
for s in 0 1 2; do /tmp/pools_$$ shift$s 500 400 11 > $T/s$s & done; wait; (echo "$H"; cat $T/s0 $T/s1 $T/s2) | gzip -9n > shift.csv.gz
/tmp/pools_$$ time > time.csv
rm -r $T /tmp/pools_$$
