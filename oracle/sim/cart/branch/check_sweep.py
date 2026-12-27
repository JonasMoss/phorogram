"""Summarize pilot rows or check the fixed 128-slab decision exactly."""
import argparse
from array import array
import csv
import gzip
import math
from pathlib import Path
import sys


def read(path, slabs, budget):
    # The archive stores the first score and differences between adjacent
    # scores. The executable emits plain scores. Both include seven counters.
    packed = path.suffix == ".gz"
    with (gzip.open(path, "rt") if packed else path.open()) as stream:
        for row in csv.reader(stream):
            n, calls, forks, merges, miss, exhausted, ambiguous, *scores = map(int, row)
            if packed:
                for i in range(1, len(scores)):
                    scores[i] += scores[i-1]
            if not (len(scores) == slabs and all(0 <= s <= 80000 for s in scores)
                    and 0 <= n <= budget and 0 <= merges <= forks <= calls
                    and 0 <= miss <= calls and exhausted in (0, 1) and ambiguous in (0, 1)
                    and (not exhausted or n == budget) and (not ambiguous or not any(scores))):
                raise ValueError("invalid trial")
            yield (n, calls, forks, merges, miss, exhausted, ambiguous), scores


def pilot(paths):
    trials = 0
    sums, squares = [0]*4096, [0]*4096
    counts = [0]*7
    largest = zero = 0
    for path in paths:
        for stats, scores in read(path, 4096, 500000):
            trials += 1
            largest = max(largest, stats[0])
            counts = [a+b for a, b in zip(counts, stats)]
            for i, s in enumerate(scores):
                sums[i] += s
                squares[i] += s*s
                zero += s == 0
    mean = [s / trials / 10000 for s in sums]
    se = [math.sqrt((v - s*s/trials)/(trials*(trials-1))) / 10000
          for s, v in zip(sums, squares)]
    print(f"n={trials} avg_midpoints={counts[0]/trials:.2f} max_midpoints={largest} "
          f"avg_forks={counts[2]/trials:.2f} avg_merges={counts[3]/trials:.2f} "
          f"exhausted={counts[5]} zero_fraction={zero/(4096*trials):.6f}")
    print(f"mean range={min(mean):.6f}..{max(mean):.6f} "
          f"minimum at i={mean.index(min(mean))} max_se={max(se):.6f}")
    return True


def product(numbers):
    # Balanced multiplication of 16,384 numerators.
    while len(numbers) > 1:
        numbers = [a*b for a, b in zip(numbers[::2], numbers[1::2])]
    return numbers[0]


def check(paths, pack=None):
    count, slabs = 16384, 128
    columns = [array("I") for _ in range(slabs)]
    counters = []
    for path in paths:
        for stats, scores in read(path, slabs, 250000):
            counters.append(stats)
            for column, s in zip(columns, scores):
                column.append(s)
    if len(counters) != count:
        raise ValueError("expected exactly 16384 trials")
    if pack:
        # Deterministic gzip metadata and a lossless integer transformation.
        with pack.open("xb") as file, gzip.GzipFile(filename="", mode="wb", fileobj=file,
                                                   mtime=0) as stream:
            for stats, row in zip(counters, zip(*columns)):
                delta = [row[0]] + [b-a for a, b in zip(row, row[1:])]
                stream.write((",".join(map(str, [*stats, *delta])) + "\n").encode("ascii"))
    threshold = 10000 * 1000000**count
    products = [product([1000000 + 3*(s-30810) for s in col]) for col in columns]
    means = [sum(col)/count/10000 for col in columns]
    worst = products.index(min(products))
    passed = sum(p >= threshold for p in products)
    print(f"n={count} exhausted={sum(c[5] for c in counters)} "
          f"ambiguous={sum(c[6] for c in counters)} "
          f"avg_midpoints={sum(c[0] for c in counters)/count:.2f}")
    print(f"mean range={min(means):.6f}..{max(means):.6f} "
          f"minimum at i={means.index(min(means))}")
    print(f"smallest product at i={worst}, log product (diagnostic only)="
          f"{math.fsum(math.log1p(3*(s-30810)/1000000) for s in columns[worst]):.6f}")
    print(f"product >= 10000 (exact): {passed}/{slabs} slabs")
    return passed == slabs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--pilot", action="store_true")
    mode.add_argument("--pack", type=Path, help="write .gz archive of the fixed test")
    parser.add_argument("paths", nargs="+", type=Path)
    args = parser.parse_args()
    if args.pack and args.pack.suffix != ".gz":
        parser.error("archive name must end in .gz")
    sys.exit(0 if (pilot(args.paths) if args.pilot else check(args.paths, args.pack)) else 1)
