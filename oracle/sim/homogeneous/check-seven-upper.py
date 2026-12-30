"""Replay the seven-bin upper test in knot-noise.md. No seed generation."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pilot", action="store_true", help="use synthetic field elements")
    parser.add_argument("--span", action="store_true", help="test the scalar span rule")
    args = parser.parse_args()
    source = Path(__file__).with_suffix(".cpp")
    seed = source.with_name("local-seven-span-seed.bin" if args.span
                            else "local-seven-upper-seed.bin")
    flags = ["-DSPAN_ONLY"] if args.span else []
    if not args.pilot and seed.stat().st_size != (25782 if args.span else 28734):
        raise ValueError("Wrong seven-bin upper seed size")
    with TemporaryDirectory() as work:
        binary = Path(work) / "seven-upper"
        run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra",
             "-fsanitize=undefined,float-cast-overflow", "-fno-sanitize-recover=all",
             *flags, source, "-o", binary], check=True)
        run([binary] if args.pilot else [binary, seed], check=True)


if __name__ == "__main__":
    main()
