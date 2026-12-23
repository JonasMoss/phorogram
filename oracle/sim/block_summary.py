"""Summarize paired losses from block_counts.cpp on stdin."""
import csv
import statistics as s
import sys
from itertools import groupby

print("law,n,grid,reps,scaled_oracle,pinned_ratio,equal_ratio,warped_ratio,selected_ratio,warp_minus_equal,paired_se,warp_win_rate")
for key, rows in groupby(csv.DictReader(sys.stdin), lambda r: (r["law"], r["n"], r["grid"])):
    runs = list(rows)
    scale = int(key[1]) ** (2 / 3)
    def mean(name):
        return s.mean(float(r[name]) for r in runs)
    base = mean("oracle")
    delta = [scale * (float(r["warped"]) - float(r["equal"])) for r in runs]
    stats = [scale * base, *(mean(name) / base for name in ("pinned", "equal", "warped", "selected")),
             s.mean(delta), s.stdev(delta) / len(delta)**0.5, mean("warp_won")]
    print(*key, len(runs), *(f"{x:.6f}" for x in stats), sep=",")
