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


if __name__ == "__main__":
    check_product()
    paired()
