"""Recreate the unbounded study in one process with the original seeds."""
import csv
import os
from pathlib import Path
import sys

for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "unbounded"))
import study


def replay(path):
    with path.open("x", newline="") as stream:
        w = csv.writer(stream, lineterminator="\n")
        w.writerow("density n grid seed id rule fixed loss m phase exact ceiling".split())
        for i, (n, batches, reps) in enumerate(((100, 10, 50), (1000, 10, 50), (10000, 20, 5))):
            for j, name in enumerate(study.names):
                for k in range(batches):
                    seed = 2500000 + 10000*i + 100*j + k
                    w.writerows(study.run((name, n, seed, reps)))
                print(name, n, flush=True)


if __name__ == "__main__":
    replay(Path(sys.argv[1]))
