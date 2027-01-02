#!/bin/sh
# Rules that use one derivative per block (implicit.txt), and the cost of a wrong derivative (wrong.txt). Four jobs at a time, about 75 seconds.
cd "$(dirname "$0")"; H=$PWD; D=$(mktemp -d); g++ -O3 -march=native -w -o "$D/imp" implicit.cpp; g++ -O3 -march=native -o "$D/wrong" wrong.cpp; cd "$D"
(for s in 1 2; do for k in 0 1 2 3; do echo "./imp $s $k 1000000 1200 10 1 i$s$k-6a
./imp $s $k 1000000 1200 10 2 i$s$k-6b
./imp $s $k 100000 960 80 1 i$s$k-5
./imp $s $k 10000 720 150 1 i$s$k-4
./imp $s $k 1000 480 200 1 i$s$k-3"; done; done
for a in "1 40 16" "1 40 32" "2 60 8" "2 60 16"; do for cap in 12 24; do echo "./wrong $a $cap 60 1 w$(echo $a-$cap | tr ' ' -)"; done; done) | xargs -P4 -L1 sh -c '$0 $1 $2 $3 $4 $5 $6 > $7'
python3 "$H/table2.py" i[12]* > "$H/implicit.txt"; cat w[12]* > "$H/wrong.txt"; rm -r "$D"
