"""Replay either part of the octave test or summarize a floating-point pilot."""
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
                    and 0 <= n <= budget and 0 <= merges <= forks and calls >= 0
                    and (slabs == 3968 or forks <= calls)
                    and 0 <= miss <= (calls + forks if slabs == 3968 else calls) and exhausted in (0, 1) and ambiguous in (0, 1)
                    and (not exhausted or n == budget) and (not ambiguous or not any(scores))):
                raise ValueError("invalid trial")
            yield (n, calls, forks, merges, miss, exhausted, ambiguous), scores


def pilot(paths, tail=False):
    offset = 128 if tail else 0
    slabs = 4096-offset
    trials = 0
    sums, squares = [0]*slabs, [0]*slabs
    counts = [0]*7
    largest = zero = 0
    for path in paths:
        for stats, scores in read(path, slabs, 250000 if tail else 500000):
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
          f"exhausted={counts[5]} zero_fraction={zero/(slabs*trials):.6f}")
    print(f"mean range={min(mean):.6f}..{max(mean):.6f} "
          f"minimum at i={offset+mean.index(min(mean))} max_se={max(se):.6f}")
    return True


def product(numbers):
    # Balanced multiplication. Both planned sizes are powers of two.
    if not numbers or len(numbers) & (len(numbers)-1):
        raise ValueError("expected a power of two")
    while len(numbers) > 1:
        numbers = [a*b for a, b in zip(numbers[::2], numbers[1::2])]
    return numbers[0]


# Integer intervals keep comparisons fast over tens of millions of scores.
UNIT = 10**30
DENOM = 10**6
BLOCK = 64


def product_bounds(column):
    """Return integers l,h with l <= UNIT times the true product <= h."""
    if len(column) % BLOCK:
        raise ValueError("incomplete product block")
    lo = hi = UNIT
    divisor = DENOM**BLOCK
    for k in range(0, len(column), BLOCK):
        num = math.prod(DENOM + 3*(s-30810) for s in column[k:k+BLOCK])
        lo = lo*num // divisor
        hi = (hi*num + divisor-1) // divisor
    return lo, hi


def decide(columns, threshold):
    """Certify each comparison and locate the true minimum, including ties."""
    bounds = [product_bounds(col) for col in columns]
    den = DENOM**len(columns[0])
    # Refine any overlap at the threshold or at the smallest upper bound.
    smallest_hi = min(hi for _, hi in bounds)
    smallest = None
    passed = 0
    for i, (lo, hi) in enumerate(bounds):
        if lo <= smallest_hi or lo < threshold*UNIT <= hi:
            num = product([DENOM + 3*(s-30810) for s in columns[i]])
            if not lo*den <= UNIT*num <= hi*den:
                raise ArithmeticError("product interval failed")
            if smallest is None or num < smallest[0]:
                smallest = num, i
            passed += num >= threshold*den
        else:
            passed += lo >= threshold*UNIT
    return passed, smallest[1], smallest[0] // den


def check(paths, pack=None, tail=False, second=False):
    if second and not tail:
        raise ValueError("no second look on the prefix")
    count = 32768 if second else 16384
    offset, slabs, threshold = (128, 3968, 20000) if tail else (0, 128, 10000)
    columns = [array("I") for _ in range(slabs)]
    counters = []
    for path in paths:
        for stats, scores in read(path, slabs, 250000):
            counters.append(stats)
            for column, s in zip(columns, scores):
                column.append(s)
    if len(counters) != count:
        raise ValueError(f"expected exactly {count} trials")
    if pack:
        # Deterministic gzip metadata and a lossless integer transformation.
        with pack.open("xb") as file, gzip.GzipFile(filename="", mode="wb", fileobj=file,
                                                   mtime=0, compresslevel=5) as stream:
            for stats, row in zip(counters, zip(*columns)):
                delta = [row[0]] + [b-a for a, b in zip(row, row[1:])]
                stream.write((",".join(map(str, [*stats, *delta])) + "\n").encode("ascii"))
    passed, worst, floor = decide(columns, threshold)
    means = [sum(col)/count/10000 for col in columns]
    print(f"n={count} exhausted={sum(c[5] for c in counters)} "
          f"ambiguous={sum(c[6] for c in counters)} "
          f"avg_midpoints={sum(c[0] for c in counters)/count:.2f}")
    print(f"mean range={min(means):.6f}..{max(means):.6f} "
          f"minimum at i={offset+means.index(min(means))}")
    print(f"smallest product at i={offset+worst}, floor={floor}, log product (diagnostic only)="
          f"{math.fsum(math.log1p(3*(s-30810)/1000000) for s in columns[worst]):.6f}")
    print(f"product >= {threshold} (exact): {passed}/{slabs} slabs")
    return passed == slabs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--pilot", action="store_true")
    mode.add_argument("--pack", type=Path, help="write .gz archive of the fixed test")
    parser.add_argument("--tail", action="store_true", help="indices 128 to 4095")
    parser.add_argument("--second", action="store_true", help="combined 32768-trial tail only")
    parser.add_argument("paths", nargs="+", type=Path)
    args = parser.parse_args()
    if args.pack and args.pack.suffix != ".gz":
        parser.error("archive name must end in .gz")
    if args.second and (not args.tail or args.pilot):
        parser.error("--second requires a guarded --tail run")
    ok = (pilot(args.paths, args.tail) if args.pilot
          else check(args.paths, args.pack, args.tail, args.second))
    sys.exit(0 if ok else 1)
