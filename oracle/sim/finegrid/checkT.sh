#!/bin/bash
# Lemma T check, run after survey2.sh (one core at a time).
# (originally waited here for survey2.sh to finish)
for spec in "1024 10297 40" "4096 65355 15" "16384 411048 6"; do
  set -- $spec
  echo "## n=$1 G=$2" >> nearknot_raw.txt
  ./nearknot $1 $2 $3 $(($1+$2)) 1 4 >> nearknot_raw.txt
done
