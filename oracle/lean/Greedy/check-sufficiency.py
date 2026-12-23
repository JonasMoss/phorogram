"""Run from the repository root with python3 oracle/lean/Greedy/check-sufficiency.py."""

import concurrent.futures as futures
import graphlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE = HERE.parent
JOBS = int(os.environ.get("GREEDY_JOBS", "2"))


def dependencies(name, modules, external):
    if name in modules:
        return
    source = (HERE / (name + ".lean")).read_text()
    imports = re.findall(r"^(?:public )?import ([\w.]+)", source, re.M)
    modules[name] = []
    for item in imports:
        if item.startswith("Greedy."):
            dep = item.split(".")[1]
            modules[name].append(dep)
            dependencies(dep, modules, external)
        elif not item.startswith("Std"):
            external.add(item + ":olean")


def check(name, directory, env):
    target = directory / "Greedy" / (name + ".olean")
    cmd = ["lean", "-j2", "-R", str(SOURCE), "-o", str(target), str(HERE / (name + ".lean"))]
    proc = subprocess.run(cmd, env=env, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    print(name, proc.stdout, flush=True)
    proc.check_returncode()
    if "sorryAx" in proc.stdout or "declaration uses `sorry`" in proc.stdout:
        raise ValueError("unproved declaration in " + name)


def main():
    modules, external = {}, set()
    dependencies("FinalCheck", modules, external)
    subprocess.run(["lake", "build", *sorted(external)], cwd=ROOT, check=True)
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=ROOT, text=True).strip()
    order = graphlib.TopologicalSorter(modules)
    order.prepare()
    with tempfile.TemporaryDirectory() as fresh, futures.ThreadPoolExecutor(JOBS) as workers:
        directory = Path(fresh)
        (directory / "Greedy").mkdir()
        env = dict(os.environ, LEAN_PATH=fresh + os.pathsep + path)
        tasks = {}
        while order.is_active():
            for name in order.get_ready():
                tasks[workers.submit(check, name, directory, env)] = name
            for task in futures.wait(tasks, return_when=futures.FIRST_COMPLETED).done:
                task.result()
                order.done(tasks.pop(task))


if __name__ == "__main__":
    main()
