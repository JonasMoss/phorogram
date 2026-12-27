"""Check the recorded CART product test, then summarize independent paired paths."""
import csv
import math
from fractions import Fraction
from pathlib import Path
from statistics import mean, stdev

HERE = Path(__file__).resolve().parent


def read_scores(name, keys):
    with (HERE / name).open() as stream:
        rows = list(csv.DictReader(stream))
    scores = {tuple(int(row[k]) for k in keys): Fraction(row["score"]) for row in rows}
    assert len(scores) == len(rows)
    assert all(0 <= q <= 8 for q in scores.values())
    return scores


def summarize(values):
    x = list(map(float, values))
    return f"{mean(x):.6f} ({stdev(x)/math.sqrt(len(x)):.6f})"


def check_product():
    scores = read_scores("grouped.csv", ["seed", "path"])
    assert set(scores) == {(s, i) for s in range(11401, 11405) for i in range(96)}
    n = len(scores)
    # Exact inequalities on the saved decimal scores, independent of log rounding.
    product = math.prod(scores.values())
    statistic = product / Fraction("3.00001")**n
    assert statistic > 1000
    assert product > 1000 * Fraction("3.00948")**n
    print("Grouped", summarize(scores.values()), "product statistic", float(statistic))


def paired():
    scores = read_scores("nested.csv", ["seed", "path", "cells"])
    keys = [(s, i) for s in range(11501, 11505) for i in range(10)]
    levels = [256, 512, 1024, 2048, 4096]
    assert set(scores) == {(*k, m) for k in keys for m in levels}
    for m in levels:
        values = [scores[k + (m,)] for k in keys]
        diff = [scores[k + (m,)] - scores[k + (1024,)] for k in keys]
        print(m, summarize(values), "minus 1024", summarize(diff))


def bridge_limit(values, shift, allowance, null, threshold):
    """Invert the fixed-sample product inequality to a millionth, downwards."""
    n = len(values)
    shifted = [shift + a for a in values]
    assert all(a >= 0 for a in shifted)
    product = math.prod(shifted)
    base = shift + allowance
    statistic = product / (base + null)**n
    if not product:
        return statistic, None
    # Use integers for the n-th root comparisons, including the offset.
    unit = 10**6
    offset = base * unit
    assert offset.denominator == 1
    numerator = product.numerator * unit**n
    denominator = threshold * product.denominator
    lo, hi = 0, 20 * unit
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**n * denominator < numerator:
            lo = mid
        else:
            hi = mid
    assert lo**n * denominator < numerator <= hi**n * denominator
    return statistic, Fraction(lo - int(offset), unit)


def bridge():
    with (HERE / "bridge.csv").open() as stream:
        data = list(csv.DictReader(stream))
    assert [int(row["seed"]) for row in data] == list(range(24101, 25461))
    for row in data:
        seed = int(row["seed"])
        assert bool(row["original"]) == (seed <= 25060)
        assert bool(row["stable"]) == (seed >= 24501)
        if row["original"] and row["stable"] and Fraction(row["original"]) > 0:
            assert row["original"] == row["stable"]
    assert 2 * (Fraction(1, 42) + Fraction(1, 2000)) < Fraction(1, 20)
    for label in ["original", "stable"]:
        rows = [row for row in data if row[label]]
        assert len(rows) == 960
        x = [Fraction(row[label]) for row in rows]
        mesh = [Fraction(row["mesh"]) for row in rows]
        assert all(0 <= value <= 8 for value in x + mesh)
        diff = [a - b for a, b in zip(x, mesh)]
        f = [min(Fraction("0.84") * d, Fraction("1.2") * d) for d in diff]
        g = [a - (a - 3)**2 / 10 for a in x]
        print(label, "zeros", x.count(0), "X", summarize(x), "mesh", summarize(mesh),
              "change", summarize(diff), "F", summarize(f), "G", summarize(g))
        tests = [
            ("paired", f, Fraction("9.6"), Fraction("0.00030"), Fraction("-0.00947"), 20),
            ("direct", g, Fraction("0.9"), Fraction("0.0075"), Fraction("3.00001"), 1000),
        ]
        for name, values, shift, allowance, null, threshold in tests:
            stat, lower = bridge_limit(values, shift, allowance, null, threshold)
            # Also cover both targets on both runs by a union bound.
            family = 42 if name == "paired" else 2000
            _, simultaneous = bridge_limit(values, shift, allowance, null, family)
            if label == "stable":
                assert stat > family
                target = Fraction("-0.004424" if name == "paired" else "3.062584")
                assert simultaneous >= target
            else:
                assert stat < threshold
            print(name, "product", float(stat), "passes", stat >= threshold,
                  "lower", float(lower) if lower is not None else "none",
                  "simultaneous", float(simultaneous) if simultaneous is not None else "none")


if __name__ == "__main__":
    check_product()
    paired()
    bridge()
