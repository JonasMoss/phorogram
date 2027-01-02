"""Summarize independent pairs from pinned.cpp. Uses only the standard library."""

from csv import DictReader
from math import exp, sqrt
from statistics import mean, stdev
import sys


def summarize(path):
    with open(path, newline="") as source:
        rows = list(DictReader(source))
    scale = float(rows[0]["S"])
    assert len(rows) % 2 == 0
    for i, row in enumerate(rows):
        assert float(row["S"]) == scale
        assert (int(row["pair"]), int(row["side"])) == divmod(i, 2)
        assert 0 < float(row["F1"]) <= float(row["N"]) <= 1 + int(row["marks"])
    # The two sampling pivots should both be uniform.
    duration = [(float(r["t"])/scale)**1.5 for r in rows]
    rayleigh = [exp(-float(r["L"])**2/(2*float(r["t"]))) for r in rows]
    print(f"S={scale:g}, pairs={len(rows)//2}, pivot means "
          f"{mean(duration):.4f} {mean(rayleigh):.4f}")
    for reward in ("F1", "N"):
        x = [float(r[reward]) for r in rows]
        local = [float(r["L"]) for r in rows]
        sq = [((x[i]*local[i+1]-x[i+1]*local[i])/scale)**2
              for i in range(0, len(x), 2)]
        print(f"{reward} ratio={sum(x)/sum(local):.5f} "
              f"mean_square={mean(sq):.5f} se={stdev(sq)/sqrt(len(sq)):.5f}")


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        summarize(filename)
