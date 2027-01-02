"""Invert four fixed tests for the finite Brownian score differences."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from random import Random
from runpy import run_path
from subprocess import run
from sys import argv
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

HERE = Path(__file__).resolve().parent
cells = run_path(str(HERE / "check-finite-scores.py"))
H, UNIT, MASS = (cells[s] for s in ("H", "UNIT", "MASS"))
BYTES = 20*2**20
MILLION = 10**6
SCALE = 10**9
PARAMS = {
    # grid, count, control budget, caps, stakes in hundredths
    64: (512, 36000, 10, (F(9), F("6.5")), (10, 11)),
    512: (128, 14000, 12, (F("2.45"), F(".82")), (53, 52)),
}


def header(grid):
    normal, rayleigh = cells["tables"](grid)

    def moment(law):
        return sum(i*i*(x-y) for i, (x, y) in enumerate(zip(law, [0]+law)))

    v = 75*moment(normal)+15*moment(rayleigh)
    a, b = v//MASS, -(-v//MASS)
    assert 0 < a <= b <= a+1
    return " ".join(map(str, [*normal, *rayleigh, *cells["cubic_costs"](), a, b]))


def product(values):
    while len(values) > 1:
        if len(values) % 2:
            values.append(1)
        values = [x*y for x, y in zip(values[::2], values[1::2])]
    return values[0]


def endpoint(k, sign, rows):
    grid, count, budget, caps, stakes = PARAMS[k]
    cap = caps[sign]
    stake = F(stakes[sign], 100)
    c0 = (800000, -900000)[sign]
    assert 1+stake*(F(c0, MILLION)-cap-budget/(k*H)) > 0
    assert len(rows) == count
    t = 10**18
    root = isqrt(int(H*t*t))
    # Round the observation up and the factor down for either sign.
    factors = []
    for row in rows:
        raw = row[sign]
        x = F(raw*(root+int(raw > 0)), t*UNIT*k)
        correction = F(row[sign+2], 1000*grid**2)/(k*H)
        assert correction >= -budget/(k*H)
        factors.append((SCALE*(1+stake*(correction-min(cap, x)))).__floor__())
    step = SCALE*stake/MILLION
    assert step.denominator == 1
    step = int(step)
    assert min(factors)+step*c0 > 0
    threshold = 10**13*SCALE**count

    def reject(point):
        return product([x+step*point for x in factors]) > threshold

    low, high = c0-1, 2*MILLION
    assert reject(high)
    while low+1 < high:
        mid = (low+high)//2
        if reject(mid):
            high = mid
        else:
            low = mid
    print(k, "+-"[sign], "first rejection in millionths", high)
    return F(high+30, MILLION)  # Add the full tail allowance.


def report(k, rows):
    p = endpoint(k, 0, rows)
    m = endpoint(k, 1, rows)

    def interval(label, lower, upper):
        print(label, "in millionths", (lower*MILLION).__floor__(),
              (upper*MILLION).__ceil__())

    if k == 64:
        interval("finite difference", -k*H*m-F(".0011"), k*H*p+F(".0011"))
        interval("terminal bracket", -m-F(".033")/(k*H), p+F(".033")/(k*H))
    else:
        interval("pressure", -m-F(".00012"), p+F(".000001"))
        lower = F("1.701864")-p-F(".000001")-H**2/6
        print("risk lower in millionths", (lower*MILLION).__floor__())


def replay(tmp, bits, small):
    for k, (grid, count, budget, _, _) in PARAMS.items():
        exe = tmp / "scores"
        run(["g++", "-O3", "-std=c++17", "-Wall", "-Wextra",
             "-fsanitize=undefined", "-fno-sanitize-recover=all", f"-DGRID={grid}",
             HERE / "check-finite-confidence.cpp", "-o", exe], check=True)
        prefix = header(grid)

        def simulate(n, audit, tape):
            return run([exe, tape], input=f"{prefix} {k} {n} {budget} {audit}",
                       capture_output=True, text=True)

        short = tmp / "short"
        short.write_bytes(b"\x00"*14)
        bad = simulate(1, 0, short)
        assert bad.returncode == 1 and "exhausted" in bad.stderr
        synthetic = tmp / "synthetic"
        synthetic.write_bytes(Random(381691).randbytes(200000))
        full = simulate(32, 1, synthetic)
        full.check_returncode()
        fast = simulate(1, 0, synthetic)
        fast.check_returncode()
        assert full.stdout.splitlines()[0].split()[:5] == fast.stdout.split()[:5]
        print(k, "centred paths and stopping checks passed", flush=True)
        if small:
            continue
        result = simulate(count, 0, bits)
        if result.returncode:
            raise RuntimeError(result.stderr)
        rows = [list(map(int, line.split())) for line in result.stdout.splitlines()]
        assert len(rows) == count and all(len(row) == 6 for row in rows)
        assert rows[-1][-1] <= BYTES*8
        print(k, "bits used", rows[-1][-1], flush=True)
        report(k, rows)


def main():
    if argv[1:] not in ([], ["--pilot"], ["--check"]):
        raise SystemExit("usage: check-finite-confidence.py [--pilot|--check]")
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        bits = HERE / "local-finite-seed.bin"
        if argv[1:] == ["--pilot"]:
            print("Synthetic pilot only.", flush=True)
            bits = tmp / "bits"
            bits.write_bytes(Random(912874217).randbytes(BYTES))
        small = argv[1:] == ["--check"]
        if not small:
            assert bits.stat().st_size == BYTES
        cells["check_lattice"]()
        cells["check_cap"]()
        cells["check_negative"]()
        replay(tmp, bits, small)


if __name__ == "__main__":
    main()
