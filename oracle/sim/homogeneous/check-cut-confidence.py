"""Continuous common-cut test with limited independence and interval paths."""
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path
from random import Random
from runpy import run_path
from subprocess import run
from sys import argv
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

HERE = Path(__file__).resolve().parent
CELLS = run_path(str(HERE / "check-finite-scores.py"))
PRIME = 2**31-1
SIZE, ORDER, BATCHES = 4096, 40, 6
BYTES = 4*(2*416*ORDER*BATCHES+16)
ENDPOINTS = [123, 140, 150, 160, 175, 185, 195, 200, 215, 220, 230, 240, 245, 250]
DEN = 100000


def cdf_table():
    unit = 1 << 52
    mesh = 512
    pairs = [CELLS["primitives"](F(i, mesh), True) for i in range(7*mesh+1)]
    for law in zip(*pairs):
        for lo, hi, density in law:
            assert 0 <= lo <= hi <= 1 and 0 <= density <= 1
            yield f"{(lo*unit).__floor__()} {(hi*unit).__ceil__()} {(density*unit).__ceil__()}"
    yield " ".join(map(str, CELLS["cubic_costs"]()))


def batch(j, p):
    """Upper bound on exactly j failures, in units of DEN**(-ORDER)."""
    even = 2*((ORDER-j)//2)
    total = sum((-1)**i*comb(SIZE-j, i)*p**(j+i)*DEN**(ORDER-j-i)
                for i in range(even+1))
    assert total > 0 and j+even <= ORDER
    return comb(SIZE, j)*total


def check_size():
    assert all(PRIME % i for i in range(2, isqrt(PRIME)+1))
    assert SIZE < PRIME and 0 < ENDPOINTS[0] and ENDPOINTS[-1] < DEN
    assert ENDPOINTS == sorted(ENDPOINTS)
    for limit, p in enumerate(ENDPOINTS):
        coeff = [batch(j, p) for j in range(limit+1)]
        scores = [1]+[0]*limit
        for _ in range(BATCHES):
            scores = [sum(coeff[j]*scores[i-j] for j in range(i+1))
                      for i in range(limit+1)]
        assert 10**13*sum(scores) < DEN**(ORDER*BATCHES)


def main():
    if argv[1:] not in ([], ["--check"], ["--pilot"]):
        raise SystemExit("usage: check-cut-confidence.py [--check|--pilot]")
    check_size()
    header = "\n".join(cdf_table())+"\n"
    small = argv[1:] == ["--check"]
    with TemporaryDirectory() as name:
        tmp = Path(name)
        exe = tmp / "cuts"
        flags = ["-fsanitize=undefined", "-fno-sanitize-recover=all"] if small else []
        run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", *flags,
             HERE / "check-cut-confidence.cpp", "-o", exe], check=True)

        def test(tape, args):
            return run([exe, tape], text=True, capture_output=True, input=header+args)

        trial = tmp / "sample"
        trial.write_bytes(b"\xff"*256)
        fail = test(trial, "1 1 1")
        assert fail.returncode == 1 and "exhausted" in fail.stderr
        trial.write_bytes(Random(93591665).randbytes(BYTES))
        check = test(trial, "1 64 1")
        check.check_returncode()
        assert "Uncertified blocks 0" in check.stdout
        print("Interval paths and limited independence checks passed", flush=True)
        if small:
            return
        tape = HERE / "local-cut-seed.bin"
        if argv[1:] == ["--pilot"]:
            print("Synthetic pilot only.", flush=True)
            tape = trial
        assert tape.stat().st_size == BYTES
        rows = test(tape, f"{BATCHES} {SIZE} 0")
        if rows.returncode:
            raise RuntimeError(rows.stderr)
        print(rows.stdout, end="")
        lines = rows.stdout.splitlines()
        assert len(lines) == BATCHES+1
        failures = sum(int(row.split()[3]) for row in lines[:-1])
        assert lines[-1] == f"Uncertified blocks {failures}"
        if not 0 <= failures < len(ENDPOINTS):
            raise SystemExit("No rejection")
        upper = F(ENDPOINTS[failures], DEN)
        print("Failure probability below", upper)
        error = F("19.6")*upper**2
        print("Pressure increment error in billionths at most", (error*10**9).__ceil__())


if __name__ == "__main__":
    main()
