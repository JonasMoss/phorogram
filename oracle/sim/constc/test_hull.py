# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Check the exact endpoints and compare four batches with a direct calculation."""

from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from math import asinh, erfc, exp, hypot, log, pi, sqrt
from statistics import NormalDist
from pathlib import Path
from tempfile import TemporaryDirectory
import struct
import subprocess
import os

import hull

rv = NormalDist().inv_cdf


def mix(x):
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) % (2**64)
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) % (2**64)
    return (x ^ (x >> 31)) % (2**32)


def path(row, k, b):
    """Use midpoint uniforms, exact-form means and a direct price for each bin."""
    inp = iter(((x ^ mix(376 * k + j + 1)) + 0.5) / 2**32 for j, x in enumerate(row))
    t = (b + next(inp)) / 4
    L = t * 1.8
    radii = [0.0]
    pt = [0.0] * 3
    for i in range(63, 0, -1):
        pt = [(i * a + sqrt(i * (i + 1)) * rv(next(inp)) / 8) / (i + 1) for a in pt]
        radii.append(hypot(*pt))
    radii.append(0.0)
    knots = [(0.0, 0.0)]
    for i in range(64):
        if i != 0 and i != 63:
            x, y = radii[i : i + 2]
            p = next(inp)
            m = (
                x + y - hypot(x - y, sqrt(-log(p + (1 - p) * exp(-128 * x * y)) / 32))
            ) / 2
            l, r = x - m, y - m
            z = abs(rv(next(inp))) / sqrt(64 * l * r)
            s = exp(2 * asinh(z / 2))
            if next(inp) < (s + r**-1 * l) / (1 + l / r) / (s + 1):
                s = 1 / s
            knots.append(((i + 1 / (1 + r / (l * s))) / 64, m))
        knots.append(((i + 1) / 64, radii[i + 1]))
    assert next(inp, None) is None
    pieces = []
    var = V = 0
    for (a, x), (b, y) in zip(knots, knots[1:]):
        d = b - a
        m = min(x, y)
        c = abs(x - y) / sqrt(d)
        M = (
            exp(c * c / 2) * erfc(c / sqrt(2)) * sqrt(pi / 2)
            if c < 30
            else 1 / c - 1 / c**3 + 3 / c**5 - 15 / c**7 + 105 / c**9
        )
        A = m * d + d**1.5 * (c + M) / 2
        J = m * d * d / 2 + d**2.5 * (c / 4 + (3 + c * c) * M / 12)
        X = a * A + J if x < y else b * A - J
        var += d**3 / 6
        V += d * (m * m + d * (c * c / 3 + 0.5)) + 2 * m * (A - m * d)
        pieces.append((A, X / A))
    # Direct double sum instead of running prefix updates.
    Q = (4 + t) * var / 4 + sum(
        A * B * (2 + t * min(x, y)) * (2 + t * (1 - max(x, y))) / (4 + t)
        for A, x in pieces
        for B, y in pieces
    )
    # Rebuild the hull by comparing adjacent slopes.
    P = []
    for x, y in knots:
        R = y + t * t * sum(A * (min(x, z) - x * z) for A, z in pieces)
        g = R - L**1.5 * x * (1 - x) / 2
        while len(P) > 1 and (P[-1][2] - P[-2][2]) / (P[-1][0] - P[-2][0]) >= (
            g - P[-1][2]
        ) / (x - P[-1][0]):
            P.pop()
        P.append((x, R, g))
    save = L**3 / 12 - sum(
        (L * (b - a)) ** 3 / 12 + (x - y) ** 2 / (b - a)
        for (a, x, _), (b, y, _) in zip(P, P[1:])
    )
    return (
        max(0, save - t**4 * var / 4)
        * exp(t - t * t * V - 0.5 * t**3 * Q)
        / (pi * sqrt(t) * L * sqrt(1 + t / 4))
    )


def check_confidence():
    # Each path credits 1/32, so each stratified batch credits 1/8.
    rows = [[n * 2**35 for n in hull.STRATA]] * hull.GROUPS
    base = F(9, 5)**2 * F("0.062293") + F(5, 9) * F("0.219174")
    with redirect_stdout(StringIO()):
        saving = base - hull.confidence(rows)
        rows[-1] = [0] * len(hull.STRATA)
        assert hull.confidence(rows) == base
    step = F(1, 10**6)
    assert saving == 123324 * step
    assert (8 * saving)**2048 <= F(1, 10**12) < (8 * (saving + step))**2048
    original = base - F("0.085556")
    assert original == F(17852749, 75000000)
    assert hull.refined_endpoint(original) == F(213986689, 900000000)


def main():
    check_confidence()
    seed = (hull.HERE / "hull-seed.bin").read_bytes()[: 4 * 376 * 4]
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "hull"
        subprocess.run(
            [
                "g++",
                "-std=c++17",
                "-O2",
                "-fopenmp",
                "-fno-fast-math",
                "-ffp-contract=off",
                hull.HERE / "hull.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        out = subprocess.check_output(
            [exe, "4"],
            input=hull.tables() + seed,
            env=dict(os.environ, OMP_NUM_THREADS="4"),
        )
    assert len(out.splitlines()) == 4
    for idx, row in enumerate(struct.iter_unpack("<376I", seed)):
        k = 0
        diffs = []
        totals = out.splitlines()[idx].split()
        assert len(totals) == 16
        for b, (n, credit) in enumerate(zip(hull.STRATA, totals)):
            direct = sum(path(row, k + j, b) for j in range(n))
            diffs.append((direct - int(credit) / 2**40) / n)
            k += n
        assert k == 256 and min(diffs) >= -1e-12 and max(diffs) < 3e-6
        print(
            f"Batch {idx + 1} direct saving minus interval credit {sum(diffs) / 4:.9f}"
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the cross-check.")
    main()
