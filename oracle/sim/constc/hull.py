# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Replay the statistical hull bound in §3l, separately from verify.py."""
from array import array
from fractions import Fraction as F
from math import lcm, prod
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

from flint import arb, ctx

from bound import CHAIN_CUBIC, CHAIN_NOISE, CUBIC, NOISE

HERE = Path(__file__).resolve().parent
GROUPS = 2048
STRATA = [1, 3, 6, 10, 15, 21, 25, 28, 29, 28, 26, 22, 17, 12, 8, 5]
ALPHA_DEN = 10**12
SCALE = F(9, 5)


def tables():
    """Certify the normal quantiles and upper Mills ratios used by hull.cpp."""
    with ctx.workprec(115):
        assert arb.pi() < 3.141592653589794
        assert 0.6931471805599452 < arb(2).log() < 0.6931471805599454
        table = array("d")
        for k in range(30, 1, -1):
            for i in range(8192, 16384):
                p = arb(i)/2**(13+k)
                z = (1-2*p).erfinv()*arb(2).sqrt()
                v = float(z)
                assert abs(z-v) < arb(2)**-45
                table.append(v)
        table.append(0.)
        for i in range(16*512+1):
            x = arb(i)/512
            m = (arb.pi()/2).sqrt()*(x*x/2).exp()*(x/arb(2).sqrt()).erfc()
            u = float(m)+2**-46
            assert m < u
            table.append(u)
        assert len(table) == 29*8192+1+16*512+1
        return table.tobytes()


def confidence(rows):
    """Invert the product test with integers. Return a one-sided bound."""
    assert len(rows) == GROUPS and sum(STRATA) == 256
    denominator = lcm(*STRATA)
    sums = []
    for row in rows:
        assert len(row) == len(STRATA) and all(0 <= x < 2**60 for x in row)
        sums.append(sum(x*(denominator//n) for x, n in zip(row, STRATA)))
    total = prod(sums)
    units = 4*denominator*2**40
    # Floor the lower confidence bound for the saving at six decimals.
    lo, hi = 0, 10**6
    lhs = total * 10**(6*GROUPS)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if (mid*units)**GROUPS*ALPHA_DEN <= lhs:
            lo = mid
        else:
            hi = mid
    base = SCALE**2*F(CUBIC)+F(NOISE)/SCALE
    print(f"Baseline using §3b inputs {float(base):.10f}")
    print(f"Arithmetic mean of credited savings {sum(sums)/(units*GROUPS):.10f}")
    print(f"Lower confidence bound for saving {lo/10**6:.6f}")
    return base-F(lo, 10**6)


def refined_endpoint(original):
    """Update both costs at fixed scale on the original confidence event."""
    assert 0 < F(CHAIN_CUBIC) < F(CUBIC)
    assert 0 < F(CHAIN_NOISE) < F(NOISE)
    reduction = SCALE**2 * (F(CUBIC) - F(CHAIN_CUBIC)) + (F(NOISE) - F(CHAIN_NOISE))/SCALE
    return original - reduction


def main():
    if not __debug__ or sys.byteorder != "little":
        sys.exit("Use a little-endian host and enable assertions.")
    seed = (HERE/"hull-seed.bin").read_bytes()
    assert len(seed) == GROUPS*376*4
    with TemporaryDirectory() as tmp:
        binary = Path(tmp)/"hull"
        subprocess.run(["g++", "-std=c++17", "-O3", "-fopenmp", "-fno-fast-math",
                        "-ffp-contract=off", str(HERE/"hull.cpp"), "-o", binary], check=True)
        print("Checking tables and replaying the fixed batches", flush=True)
        env = os.environ.copy()
        env.setdefault("OMP_NUM_THREADS", "4")
        result = subprocess.check_output([binary, str(GROUPS)], input=tables()+seed, env=env)
    upper = confidence([list(map(int, s.split())) for s in result.splitlines()])
    refined = refined_endpoint(upper)
    print("Statistical upper endpoint with §3b", upper, float(upper))
    print("Statistical upper endpoint with sharper costs, same draw", refined, float(refined))
    print("One-sided error probability at most 1e-12 under uniform independent seed words.")
    assert upper < F("0.238037") and refined < F("0.237763")


if __name__ == "__main__":
    main()
