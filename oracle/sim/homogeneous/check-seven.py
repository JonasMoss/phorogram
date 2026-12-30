"""Replay statistical lower tests for the seven-bin rules. See knot-noise.md."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def table():
    # Same equal-probability radius classes as the large-group test,
    # now with v0=1.073. Reuse the rational quantile and moment bounds.
    shared = run_path(str(Path(__file__).with_name("check-group-confidence.py")))
    v, h, unit = F(1073, 1000), F(19, 160), 1 << 30
    step = shared["sqrt_lo"](h**3/v)
    err = shared["ERR"]
    tail = shared["tail"]
    for j in range(256):
        a, b, c, d = tail(j)
        e, f, g, h1 = tail(j+1)
        xl, xr = 256*step*(a-f), 256*(step+err)*(b-e)
        rl, rr = (3-(3+256*(d-g))/v)/2, (3-(3+256*(c-h1))/v)/2
        x, r = (unit*xl).__floor__(), (unit*rl).__floor__()
        assert 0 < x <= unit//4 and -10*unit <= r <= 2*unit
        assert unit*xr <= x+2 and unit*rr <= r+2
        yield f"{x} {r}\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pilot", action="store_true", help="use synthetic words only")
    parser.add_argument("--span", action="store_true", help="test all prices for the scalar span rule")
    args = parser.parse_args()
    src = Path(__file__).with_suffix(".cpp")
    seed = src.with_name("local-seven-span-lower-seed.bin" if args.span
                         else "local-seven-seed.bin")
    flags = ["-DSPAN_ONLY"] if args.span else []
    if not args.pilot:
        assert seed.stat().st_size == 8*((231+2*(960-1)) if args.span else (199+2*(640-1)))
    with TemporaryDirectory() as work:
        binary = Path(work) / "seven"
        run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra",
             "-fsanitize=undefined,float-cast-overflow", "-fno-sanitize-recover=all",
             *flags, src, "-o", binary], check=True)
        run([binary] if args.pilot else [binary, seed], input="".join(table()), text=True, check=True)


if __name__ == "__main__":
    main()
