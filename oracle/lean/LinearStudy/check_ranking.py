"""Rebuild the ranking study and audit the axioms of the advertised results."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    subprocess.run(["lake", "build", "GeneralPilot.Spline:olean", "Mathlib.Tactic:olean"],
                   cwd=ROOT, check=True)
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=ROOT, text=True).strip()
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as fresh:
        env = dict(os.environ, LEAN_PATH=fresh + os.pathsep + path)
        target = Path(fresh) / "LinearStudy"
        target.mkdir()
        for name in ["Half", "Projection", "PilotChoice", "Shrinkage", "RankingCheck"]:
            src = HERE / (name + ".lean")
            print("Checking", src.name, flush=True)
            args = ["lean", "-j2", "-R", HERE.parent, "-o", target / (name + ".olean"), src]
            run = subprocess.run(args, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            if "sorry" in run.stdout:
                raise ValueError("unproved declaration in " + name)
            reports = re.findall(r"depends on axioms: \[([^\]]*)\]", run.stdout)
            if len(reports) != src.read_text().count("#print axioms"):
                raise ValueError("incomplete axiom audit in " + name)
            for report in reports:
                if set(report.split(", ")) - ALLOWED:
                    raise ValueError("unexpected axioms " + report)


if __name__ == "__main__":
    main()
