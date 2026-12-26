#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -fopenmp renewal.cpp -o "$tmp/renewal"
OMP_NUM_THREADS=4 "$tmp/renewal" | (read -r header; echo "$header"; sort -t, -k1,1n -k2,2n) > "$tmp/raw.csv"
python3 - "$tmp/raw.csv" <<'PY'
import pandas as pd, sys
d = pd.read_csv(sys.argv[1])
assert len(d)==26*60
a = d.groupby('den')[['contacts','selected']].sum()
a['mean'] = a.selected/a.contacts
d['resid'] = d.selected-d.contacts*d.den.map(a['mean'])
a['sem'] = d.groupby('den').resid.std()*60**.5/a.contacts
a['scaled'] = a['mean']*a.index**.2
dyadic = a.index.isin([2**i for i in range(21)])
main = a.loc[dyadic].copy()
main.index = main.index.astype(int)
main.to_csv('renewal.csv', float_format='%.8f')
checks = a.loc[~dyadic].copy()
checks.index = (1/checks.index).round(3)
checks.index.name = 'z'
checks.sort_index().to_csv('threshold.csv', float_format='%.8f')
PY
