#!/bin/sh
# All batches behind oracle/explore/second-order.md, four processes at a time. About half an hour in all.
# Writes batches.txt and output.txt. The committed batches are the same runs with some other seeds, and three seeds for the pilots.
# Mean, standard error pairs; see the heads of local.cpp and finite.cpp.
cd "$(dirname "$0")" && d=$(mktemp -d)
g++ -O3 -march=native -ffast-math -fopenmp-simd -o "$d/local" local.cpp
g++ -O3 -march=native -ffast-math -fopenmp-simd -o "$d/finite" finite.cpp
four() { p=$1; a=$2; shift 2; for s in 1 2 3 4; do "$d/$p" $a $s "$@" > "$d/o$s" & done; wait; cat "$d"/o?; }
{
# the local model: edges on a mesh, Poisson counts, a critical point
for a in "16 100 25000" "32 100 30000" "64 100 5000" "128 100 2000" "256 100 600"; do four local "W $a"; done
for a in "8 100 10000:4" "16 100 4000:4" "32 100 2000:4" "64 100 700:4" "128 100 250:4" "16 100 4000:1" "16 100 2000:8" "8 100 5000:16" "32 100 1500:8"; do four local "P ${a%:*}" ${a#*:}; done
for a in "32 6 60000" "32 12 30000" "32 24 15000" "64 12 2500" "128 12 1000"; do four local "Q $a"; done
# pilots in the local model
four local "X 64 60 250" S:.02 S:-.02 S:.05 S:-.05 S:.1 S:-.1 S:.2 S:-.2 S:.3 S:-.3 S:.4 S:-.4 S:.7 S:1 S:2 S:5
four local "X 64 60 250" O:.1:.05 O:.25:.05 O:.5:.05 O:1:.05 O:2:.05 O:4:.05 O:8:.05 O:16:.05 B:.02 B:.05 B:.1 B:.2 M:4 M:8 M:16 M:32 E:4 E:8 E:16 E:32
# densities: the oracle, and the rules
for f in 0 1 2; do four finite "100 $f 10000" 4 p; four finite "300 $f 6000" 4 p; four finite "1000 $f 2500" 2 p; four finite "3000 $f 700" 1 p; done
for f in 0 1 2; do four finite "500 $f 1000" 2 r; four finite "2000 $f 300" 1 r; four finite "10000 $f 60" 1 r; four finite "100000 $f 100" -256 r; done
four finite "500 3 300" 2 r; four finite "2000 3 80" 1 r; four finite "100000 3 40" -256 r
} | grep -v '^$\|^X' > batches.txt
python3 table.py > output.txt
{ "$d/local" X 32 60 1500 41 S:.05 S:-.05 B:.05 M:16; "$d/local" X 128 60 150 42 S:.05 S:-.05 B:.05 M:16; } > mesh.txt
python3 spectrum.py > spectrum.txt
