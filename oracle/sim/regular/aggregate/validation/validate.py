"""Re-create the published summaries, then check paired finite-menu diagnostics."""
import argparse
import csv
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from replay import HERE, replay, study  # sets single-threaded BLAS before NumPy
import numpy as np
import pandas as pd

ROOT = HERE.parent
LINE = ROOT / "unbounded"
sys.path.insert(0, str(ROOT))
import experiment
import above  # registers the remaining study densities in experiment.families


def bounded(path):
    # Above adds three tilt diagnostics after the seventeen benchmark laws.
    names = [s for s in above.families if s not in ("uniform", "tilt025", "tilt05")]
    assert len(names) == 17
    with path.open("x", newline="") as stream:
        w = csv.writer(stream)
        w.writerow("density n seed lo hi fixed rule id loss bins".split())
        for i, n in enumerate((100, 1000)):
            for j, name in enumerate(names):
                for k in range(10):
                    seed = 1410000 + 10000*i + 100*j + k
                    w.writerows(experiment.one((name, n, 100, seed, False)))
                print(name, n, flush=True)


def paired(name, n, group, half):
    # Use the exact same seed and replicate in all four comparisons.
    keys = ["seed", "id"]
    d = group.pivot(index=keys, columns=["grid", "rule"],
                    values=["loss", "m", "phase", "fixed", "exact"])
    assert len(d) == (100 if n == 10000 else 500) and not d.isna().any().any()
    benchmark = "anchored" if half else "shifted"
    fixed = d["fixed", "anchored", "weighted"]
    oracle = d["loss", benchmark, "hindsight"]
    anchor = d["loss", "anchored", "weighted"]
    anchor_match = ((d["m", "anchored", "weighted"] == d["m", benchmark, "hindsight"]) &
                    (d["phase", "anchored", "weighted"] == d["phase", benchmark, "hindsight"]))
    for grid in (["anchored"] if half else ["anchored", "shifted"]):
        def val(col, method="weighted", menu=grid):
            return d[col, menu, method]

        def matches(menu):
            return ((val("m") == val("m", "hindsight", menu)) &
                    (val("phase") == val("phase", "hindsight", menu)))

        assert (matches(grid) == val("exact")).all()
        exact = matches(benchmark).astype(int)
        exact_delta = exact - anchor_match.astype(int)
        regret = val("loss") - oracle
        own = val("loss") - val("loss", "hindsight")
        delta = (val("loss") - anchor) / fixed
        assert regret.min() >= -1e-12 and own.min() >= -1e-12
        assert (regret >= own - 1e-12).all()
        yield dict(domain="half" if half else "line", density=name, n=n,
                   reps=len(d), grid=grid, own_match=matches(grid).mean(),
                   common_match=exact.mean(), common_match_se=exact.sem(),
                   match_delta=exact_delta.mean(), match_delta_se=exact_delta.sem(),
                   common_count_match=(val("m") == val("m", "hindsight", benchmark)).mean(),
                   own_regret=own.mean(), own_regret_se=own.sem(),
                   common_regret=regret.mean(),
                   common_regret_se=regret.sem(), common_relative=(regret / fixed).mean(),
                   common_relative_se=(regret / fixed).sem(),
                   delta=delta.mean(), delta_se=delta.sem())


def diagnostics(path):
    d = pd.read_csv(path)
    rows = []
    assert len(d) == 79200
    for (name, n), group in d.groupby(["density", "n"]):
        rows.extend(paired(name, n, group, name in study.names[4:]))
    out = pd.DataFrame(rows).sort_values(["domain", "density", "n", "grid"])
    assert len(out) == 36
    return out


def compare(path, reference):
    actual, expected = pd.read_csv(path), pd.read_csv(reference)
    pd.testing.assert_frame_equal(actual, expected, check_exact=False, rtol=1e-8, atol=1e-12)
    print(reference.name, len(actual), "rows, byte-identical:", path.read_bytes() == reference.read_bytes())


def verify(work):
    for script, args in [(ROOT / "report.py", ["test", "single"]), (LINE / "report.py", [])]:
        subprocess.run([sys.executable, script, *args], cwd=work, check=True,
                       stdout=subprocess.DEVNULL)
    for ref in [ROOT / "test-summary.csv", LINE / "summary.csv", LINE / "phases.csv"]:
        compare(work / ref.name, ref)
    diagnostics(work / "draws.csv").to_csv(work / "paired.csv", index=False, float_format="%.9g")
    compare(work / "paired.csv", HERE / "paired.csv")
    # The bounded verification script reads experiment.py in its working directory.
    (work / "experiment.py").write_bytes((ROOT / "experiment.py").read_bytes())
    for script in [ROOT / "verify.py", LINE / "verify.py"]:
        subprocess.run([sys.executable, script], cwd=work, check=True)


def run():
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true",
                        help="use locally generated test.csv and unbounded/draws.csv")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        if args.cached:
            for source in (ROOT / "test.csv", LINE / "draws.csv"):
                shutil.copyfile(source, work / source.name)
        else:
            bounded(work / "test.csv")
            replay(work / "draws.csv")
        verify(work)


if __name__ == "__main__":
    run()
