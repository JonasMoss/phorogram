"""Check the fixed-length test from the recorded integer scores."""
import csv
import math
from pathlib import Path
import sys

count = 16384
target = 30810  # 3.081 including all one-sided allowances
scale = 10000
threshold = 10000


def check(path):
    with path.open() as stream:
        rows = [tuple(map(int, row)) for row in csv.reader(stream)]
    if len(rows) != count:
        raise ValueError("test requires exactly 16384 rows")
    for s, m, u, exhausted, ambiguous in rows:
        if not (0 <= s <= 8*scale and 0 <= m <= 250000 and u >= 0
                and exhausted in (0, 1) and ambiguous in (0, 1)
                and (not ambiguous or s == 0)):
            raise ValueError("invalid trial record")
    scores = [r[0] for r in rows]
    # Each factor is 1 + (3/100)*(s/10000 - 3.081).
    denom = 100*scale
    product = math.prod(denom + 3*(s-target) for s in scores)
    passed = product >= threshold * denom**count
    print(f"n={count} mean={sum(scores)/scale/count:.6f} "
          f"exhausted={sum(r[3] for r in rows)} ambiguous={sum(r[4] for r in rows)}")
    print(f"log product (diagnostic only)={sum(math.log1p(3*(s-target)/denom) for s in scores):.6f}")
    print(f"product >= {threshold} (exact integer comparison): {passed}")
    return passed


if __name__ == "__main__":
    sys.exit(0 if check(Path(sys.argv[1])) else 1)
