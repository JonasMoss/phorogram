"""Movable dip with different height walls on each side. See knot-noise.md."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--geometry', action='store_true',
                      help='construct the score walls at level 8 without integrating')
    mode.add_argument('--level', type=int, choices=range(4, 33),
                      help='check one level, including its probability')
    mode.add_argument('--outside', action='store_true',
                      help='crossings outside all tilted walls, levels 1 through 13')
    args = parser.parse_args()
    if args.outside:
        a, b = 1, 13
    elif args.geometry:
        a = b = 8
    elif args.level is not None:
        a = b = args.level
    else:
        a, b = 4, 32
    source = Path(__file__).with_suffix('.cpp')
    with TemporaryDirectory() as work:
        binary = Path(work) / 'arms'
        run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-fsanitize=undefined',
             '-fno-sanitize-recover=all', source, '-o', binary], check=True)
        run([binary], input=f'{a} {b} {2 if args.outside else int(args.geometry)}\n', text=True, check=True)


if __name__ == '__main__':
    main()
