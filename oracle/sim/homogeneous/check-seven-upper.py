"""Replay the seven-bin upper test in knot-noise.md. No seed generation."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pilot", action="store_true", help="use synthetic field elements")
    pilot = parser.parse_args().pilot
    source = Path(__file__).with_suffix(".cpp")
    seed = source.with_name("local-seven-upper-seed.bin")
    if not pilot and seed.stat().st_size != 28734:
        raise ValueError("Wrong seven-bin upper seed size")
    with TemporaryDirectory() as work:
        binary = Path(work) / "seven-upper"
        run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra",
             "-fsanitize=undefined,float-cast-overflow", "-fno-sanitize-recover=all",
             source, "-o", binary], check=True)
        run([binary] if pilot else [binary, seed], check=True)


if __name__ == "__main__":
    main()
