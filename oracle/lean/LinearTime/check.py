"""Compile the local proof graph from source and check all public axioms."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def compile_one(name, target, env):
    src = HERE / (name + ".lean")
    args = ["lean", "-j2", "-R", str(HERE.parent), "-o", str(target / (name + ".olean")), str(src)]
    result = subprocess.run(args, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(name, result.stdout, flush=True)
    result.check_returncode()
    if "sorryAx" in result.stdout or "declaration uses `sorry`" in result.stdout:
        raise ValueError("unproved declaration in " + name)
    if name == "Check":
        reports = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
        if len(reports) != src.read_text().count("#print axioms"):
            raise ValueError("incomplete axiom audit")
        for report in reports:
            if set(report.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError("unexpected axioms " + report)


def main():
    external, graph = set(), {}
    for src in HERE.glob("*.lean"):
        imports = re.findall(r"^import ([\w.]+)", src.read_text(), re.M)
        graph[src.stem] = [i.split(".")[1] for i in imports if i.startswith("LinearTime.")]
        external.update(i + ":olean" for i in imports if not i.startswith("LinearTime."))
    subprocess.run(["lake", "build", *sorted(external)], cwd=ROOT, check=True)
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=ROOT, text=True).strip()
    order = TopologicalSorter(graph)
    order.prepare()
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as fresh, ThreadPoolExecutor(3) as pool:
        env = dict(os.environ, LEAN_PATH=fresh + os.pathsep + path)
        target = Path(fresh) / "LinearTime"
        target.mkdir()
        tasks = {}
        while order.is_active():
            for name in order.get_ready():
                tasks[pool.submit(compile_one, name, target, env)] = name
            for job in wait(tasks, return_when=FIRST_COMPLETED).done:
                job.result()
                order.done(tasks.pop(job))


if __name__ == "__main__":
    main()
