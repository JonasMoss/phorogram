#!/bin/sh
# One second in all. Writes patterns.txt.
cd "$(dirname "$0")" && b=$(mktemp) && g++ -O3 -march=native -ffast-math -std=c++17 patterns.cpp -o "$b"
{ echo "r u cost se excess se"; while read r n; do "$b" $r $n 7; done <<END
.4 4000
.55 4000
.7 4000
1 3000
1.4 3000
2 2000
3 1000
4 800
8 200
END
} > patterns.txt
