# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Replay the computer-assisted histogram bounds. Run with uv run verify.py."""
import argparse
import json
from pathlib import Path
from shutil import which
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic


def stage(name, check, *args):
    print(f"\nChecking {name}", flush=True)
    start = monotonic()
    result = check(*args)
    print(f"Passed {name} in {monotonic()-start:.1f}s", flush=True)
    return result


def refinement(node, cubic, noise, saving):
    import bound

    script = Path(__file__).with_name("children.js")
    data = subprocess.check_output([node, script, "--json"], text=True)
    return bound.refined_upper(cubic, noise, saving, **json.loads(data))


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        sys.exit("Verification requires assertions. Disable -O and PYTHONOPTIMIZE.")
    node = which("node")
    if not node:
        sys.exit("Verification requires Node.js (node on PATH).")
    try:
        import flint
    except ImportError:
        sys.exit(f"Verification requires python-flint==0.9.0. Try uv run {sys.argv[0]}")
    if flint.__version__ != "0.9.0":
        sys.exit(f"Expected python-flint==0.9.0, found {flint.__version__}.")

    start = monotonic()
    print("Computer-assisted histogram bounds", flush=True)
    import bound
    stage("bound.py (rational estimates)", bound.chains)

    # Match the precisions of the standalone scripts. Import each group
    # inside its context because the modules initialize Arb constants.
    with flint.ctx.workprec(100):
        import chord
        import excursion
        import split
        chord_k = stage("chord.py (3c)", chord.certify)
        height = stage("chord.py (3f)", chord.conditional)
        cubic, noise = stage("excursion.py (3b)", excursion.split_inputs)
        saving = stage("split.py (3d)", split.certify_splits, cubic, noise)
        upper = stage("children.js (3e)", refinement, node, cubic, noise, saving)

    with flint.ctx.workprec(150):
        import curvature
        import conditional_shift
        import second_order
        import bin_test
        stage("curvature.py (3g)", curvature.certify)
        stage("conditional_shift.py (3h)", conditional_shift.brownian, height)
        stage("conditional_shift.py (Proposition 11)", conditional_shift.grid_correction,
              height, upper)
        stage("second_order.py (3i)", second_order.brownian, height)
        grid = stage("second_order.py (grid corollary)", second_order.grid_correction,
                     height, upper)
        lower = stage("bin_test.py (3j and 3k)", bin_test.brownian, height)

    stage("bound.py (consequences)", bound.consequences, chord_k, lower, upper, grid)
    print(f"All numerical certificates passed in {monotonic()-start:.1f}s.")


if __name__ == "__main__":
    # A one-digit edit can preserve both file size and whole-second mtime.
    # Use a fresh cache so imports always read the current certificate sources.
    with TemporaryDirectory() as cache:
        sys.pycache_prefix = cache
        main()
