#!/bin/sh
# Four processes at a time, about one minute in all. Prints batches, then the table in output.txt.
cd "$(dirname "$0")" && d=$(mktemp -d) && g++ -O3 -march=native -o "$d/oracle" oracle.cpp
while read n samples g; do
  for s in 1001 1002 1003 1004; do "$d/oracle" $n $samples $g $s > "$d/$n.$s" & done; wait
done <<END
30 20000 8
100 10000 4
300 5000 4
1000 900 4
3000 450 2
10000 90 1
END
cat "$d"/[0-9]* > batches.txt && python3 table.py
