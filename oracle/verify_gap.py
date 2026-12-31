"""Recheck the Brownian gap calculation. See knot-noise.md, 'Resuming the radius-six calculation'."""
import argparse
import csv
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction
from functools import partial
from itertools import zip_longest
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic

ORACLE = Path(__file__).resolve().parent
SIM = ORACLE / "sim" / "homogeneous"
PYTHON = sys.executable
LOCAL = ("groups", "replacement", "pairs", "phases", "triples", "sharing", "arms")
# Reproduction list from homogeneous-gap.md, sections 10 and 11.
BOUNDS = ("dilation", "signed-bridge", "jump-plateau", "lag", "isotonic", "count")


def run(*args, cwd=SIM, status=0, diagnostic=b""):
    p = subprocess.run(args, cwd=cwd, capture_output=True)
    if p.returncode != status or diagnostic not in p.stderr + p.stdout:
        command = " ".join(map(str, args))
        tail = (p.stdout[-700:] + p.stderr[-2000:]).decode(errors="replace")
        raise RuntimeError(f"{command} exited {p.returncode}, expected {status} {diagnostic!r}\n{tail}")
    return p.stdout


def compare(name, actual, *, quick=False):
    expected = (SIM / name).read_bytes().splitlines(keepends=True)
    if quick:  # Keep the header and the complete 8-step batch.
        expected = expected[:1] + [line for line in expected[1:] if line.startswith(b"8,")]
    for i, (old, new) in enumerate(zip_longest(expected, actual.splitlines(keepends=True)), 1):
        if old != new:
            raise RuntimeError(f"{name} line {i} differs\n  saved {old!r}\n  built {new!r}")


def global_reports(tmp):
    # Start without any reports. A missing output must never pass by reading a stale copy.
    for name in ("global-mesh.py", "global-tail.py", "tess-check.py", "tess-tail-check.py",
                 "tess-validation.txt"):
        shutil.copyfile(SIM / name, tmp / name)
    meshes = sorted(SIM.glob("global-*.in"))
    for mesh in meshes:
        for path in (mesh, mesh.with_suffix(".txt")):
            shutil.copyfile(path, tmp / path.name)
    checker = SIM / "global-check.py"
    compare("global-results.txt", run(PYTHON, checker, "--report", cwd=tmp))
    reports = {p.stem + "-faces.csv" for p in meshes}
    for directory in (SIM, tmp):
        found = {p.name for p in directory.glob("global-*-faces.csv")}
        if not reports or found != reports:
            raise RuntimeError(f"unexpected report set in {directory}: {found ^ reports}")
    for name in sorted(reports):
        compare(name, (tmp / name).read_bytes())

    # One valid block gives insufficient evidence. Exercise both exit paths.
    scores = tmp / "global-small.txt"
    n = len(scores.with_suffix(".in").read_bytes().splitlines())
    scores.write_bytes(b"".join(scores.read_bytes().splitlines(keepends=True)[:n]))
    run(PYTHON, checker, cwd=tmp, status=1, diagnostic=b"No global rejection")
    run(PYTHON, checker, "small", cwd=tmp, status=1, diagnostic=b"faces 0 / 11")


def guard_tests(tmp):
    guarded = ["check-banded-filter", "check-finite-scores", "check-product-leaves",
               "check-cut-insertion", "check-cut-confidence", "check-periodic-filter",
               "check-endpoint-envelope",
               "global-check", "global-regression", "check-response", "check-exclusions",
               "check-fractional", "check-half-bridge", "check-three-noise",
               "check-local-cylinders", "strip-e"]
    guarded.extend("check-" + name for name in BOUNDS)
    guarded.extend("check-local-" + name for name in (*LOCAL, "mixture", "slopes"))
    for stem in guarded:
        run(PYTHON, "-O", stem + ".py", status=1, diagnostic=b"assertions")
    for stem in ("check-half-bridge", "check-local-halves", "check-local-strips",
                 "check-local-arms", "check-local-rivals", "check-local-mixture", "check-local-scan"):
        run("g++", "-std=c++17", "-DNDEBUG", "-E", stem + ".cpp", "-o", "/dev/null",
            status=1, diagnostic=b"assertions required")
    for cmd in ("local-triples --overlap 128 2", "local-triples 8a", "local-triples 8 1",
                "local-triples --levels keep.csv 8 2 extra", "local-triples --levels --overlap",
                "check-local-halves pair 1 0", "check-local-halves central 1 19",
                "check-local-halves pair 1 2x", "check-local-halves dual 1 1",
                "check-local-halves dense 1 3", "check-local-halves integral 1 3",
                "check-local-halves ceiling 1 3", "check-local-halves locations 1 10",
                "check-local-halves depth 1 12", "check-local-halves depth-mean 2 4",
                "check-local-halves depth-locations 1 10", "check-local-halves depth 0 3",
                "check-local-rivals extra", "check-local-strips extra"):
        exe, *args = cmd.split()
        if run(tmp / exe, *args, cwd=tmp, status=2, diagnostic=b"usage:"):
            raise RuntimeError(f"unexpected output for invalid command {cmd}")
    if (tmp / "keep.csv").exists():
        raise RuntimeError("invalid run opened its output file")


def lattice(tmp, quick, overlap):
    grid = ["8"] if quick else []
    if overlap:
        data = run(tmp / "local-triples", "--overlap", *grid, cwd=tmp)
        compare("local-overlap.csv", data, quick=quick)
    else:
        levels = tmp / "local-levels.csv"
        data = run(tmp / "local-triples", "--levels", levels, *grid, cwd=tmp)
        compare("local-triples.csv", data, quick=quick)
        compare(levels.name, levels.read_bytes(), quick=quick)
    return list(csv.DictReader(data.decode().splitlines()))


def check_depth_four(triples, overlap, quick):
    """Both simulation modes use the same paths and must agree at depth four."""
    grids = ["8"] if quick else ["8", "16", "32", "64"]
    if [r["steps"] for r in triples] != grids or len(overlap) != 2 * len(grids):
        raise RuntimeError("incomplete lattice batches")
    for i, row in enumerate(overlap):
        t = triples[i // 2]
        loose = i % 2
        if row["tolerance_factor"] != str(loose) or any(
                row[k] != t[k] for k in ("steps", "paths", "seed")):
            raise RuntimeError(f"unmatched overlap row {i + 2}")
        for key, other in (("h4", "joint_large_tolerance" if loose else "local"),
                           ("levels4", "levels_large_tolerance" if loose else "levels")):
            for suffix in ("", "_se"):
                if row[key + suffix] != t[other + suffix]:
                    raise RuntimeError(f"overlap row {i + 2} disagrees on {key + suffix}")


def check_sums(output):
    """Recombine the actual integer rows, including terms computed by other programs."""
    def rows(name, prefix, width):
        return [tuple(map(int, line.split()[-width:])) for line in output[name].decode().splitlines()
                if line.startswith(prefix)]

    def halves(name, n):
        values = [line.split() for line in output[name].decode().splitlines()
                  if line.startswith(name + " ")]
        if [int(v[1]) for v in values] != list(range(1, n + 1)):
            raise RuntimeError(f"incomplete {name} rows")
        return [int(v[-1]) for v in values]

    central = halves("central", 18)
    dual = halves("dual", 3)
    dense = halves("dense", 20)
    if any(hi < lo for hi, lo in zip(dense, dual)):
        raise RuntimeError("refinement lost mass")
    locations = halves("locations", 9)
    panels = [s.split() for s in output["locations"].decode().splitlines()
              if s.startswith("level ")]
    if len(panels) != 6*len(locations):
        raise RuntimeError("incomplete location groups")

    def first_gap(j, ratio):
        # Exclude coarse gaps which might already be in the finer convolution.
        v, a = Fraction(j, 4), Fraction(6859, 12000)
        square = v + max(0, v-a)**2 / (4*a)
        coarse, fine = (1 + isqrt((x.numerator-1)//x.denominator)
                        for x in (96**2*square, (96*ratio)**2*square))
        # Each of two fine indices has a residue of at most ratio - 1.
        return 1 + coarse + (2*(ratio-1)-fine)//ratio

    for j, bound in enumerate(locations, 1):
        first, total = first_gap(j, 3), 0
        for index, last in enumerate((5, 10, 17, 27, 42, 64)):
            row = panels[6*(j-1)+index]
            if len(row) != 8 or row[:5] != ["level", str(j), "gap", str(first), str(last)]:
                raise RuntimeError("wrong location group")
            early, late, running = map(int, row[5:])
            total += early + late
            if min(early, late) < 0 or total != running:
                raise RuntimeError("wrong location sum")
            first = last + 1
        if total != bound:
            raise RuntimeError("wrong location total")
    depth = halves("depth", 11)
    placed = halves("depth-locations", 9)
    groups = [s.split() for s in output["depth-locations"].decode().splitlines()
              if s.startswith("depth gap ")]
    if len(groups) != 5*len(placed):
        raise RuntimeError("missing two-depth groups")
    early, late = [], []
    for j, bound in enumerate(placed, 1):
        start = first_gap(j, 3 if j <= 6 else 2)
        early_sum = late_sum = 0
        for index, end in enumerate((7, 16, 27, 43, 64)):
            row = groups[5*(j-1)+index]
            if len(row) != 8 or row[:5] != ["depth", "gap", str(j), str(start), str(end)]:
                raise RuntimeError("wrong two-depth gap")
            left, right, running = map(int, row[5:])
            early_sum += left
            late_sum += right
            if left <= 0 or right < 0 or (right > 0) != (j <= 3) or early_sum + late_sum != running:
                raise RuntimeError("wrong two-depth sum")
            start = end + 1
        early.append(early_sum)
        late.append(late_sum)
        if early_sum + late_sum != bound:
            raise RuntimeError("wrong two-depth total")
    unit = rows("groups", "At one, level, cut at zero", 3)
    reversals = rows("sharing", "Second-triple reversals, lower bound in trillionths:", 1)
    sides = rows("sharing", "Positive and negative shifts in trillionths:", 2)
    if (len(sides) != 1 or sides[0][0] < 19490 or sides[0][1] < 19726 or
            len(reversals) != 1 or reversals[0][0] - sum(sides[0]) not in (0, 1)):
        raise RuntimeError("invalid shift decomposition")
    pair = halves("pair", 74)
    groups = rows("groups", "Level, cut at zero", 3)
    falling = rows("sharing", "Falling paths, additional first-level billionths:", 1)
    dips = rows("sharing", "Second-triple additions, first-level billionths:", 1)
    shifts = rows("sharing", "Disjoint shifted reversals, first-level billionths:", 1)
    extra = rows("replacement", "First and last pair index", 3)
    if [i for i, _, _ in groups] != list(range(1, 5)) or [
            i for a, b, _ in extra for i in range(a, b + 1)] != list(range(1, 41)):
        raise RuntimeError("incomplete score contributions")
    if len(falling) != 1 or falling[0][0] < 3194:
        raise RuntimeError("missing or insufficient falling-path contribution")
    if len(dips) != 1 or dips[0][0] < 500:
        raise RuntimeError("missing or insufficient second-triple contribution")
    if len(shifts) != 1 or shifts[0][0] < 8:
        raise RuntimeError("missing or insufficient shifted reversals")
    first = central[0] + falling[0][0]
    if first < 91012256 or first + groups[0][2] < 91646540:
        raise RuntimeError("first-level bounds too low")
    levels = first + sum(central[1:]) + sum(mass for _, _, mass in groups)
    # Only the disjoint subset of reversals can be added to the dip mass.
    added = dips[0][0] + shifts[0][0]
    if first + groups[0][2] + added < 91647048 or levels + added < 189344603:
        raise RuntimeError("second-triple bounds too low")
    if [i for i, _, _ in unit] != [1, 2, 3] or len(reversals) != 1 or reversals[0][0] < 39216:
        raise RuntimeError("missing unit-height contributions or reversals")
    # Each mesh has its own disjoint location credits.
    for values, minima in [(dual, (141768845, 66609735, 33775985)),
                           (dense, (146558372, 69764493, 35632186, 18653748, 9984941, 5282559,
                                    2770973, 1449437, 737045, 368885, 188391, 93601,
                                    46350, 22222, 10411, 4819, 2129, 919,
                                    370, 138)),
                           (locations, (14972427, 10175654, 7029719, 4636432, 2954482, 1813273,
                                        1075872, 593863, 329895)),
                           (depth, (155201096, 78134504, 42579308, 24352200, 14249987,
                                    8250653, 4752063, 2714596, 1528025, 838261, 476787)),
                           (early, (6896344, 6299464, 4959969, 3514203, 2093334, 1378169,
                                    870670, 531977, 313982)),
                           (late, (615965, 233385, 110114, 0, 0, 0, 0, 0, 0))]:
        if any(a < b for a, b in zip(values, minima)):
            raise RuntimeError("neighbour or location bounds too low")
    if any(a < b for a, b in zip(dense, central)):
        raise RuntimeError("neighbour calculation lost mass")
    # Recheck the two coarser score bounds independently of the new credit.
    steps = rows("groups", "Descending walls, level, fixed, interval", 3)
    required = [(1, 842061, 1368011), (2, 137232, 184654), (3, 6846, 7327)]
    if len(steps) != 3 or any(i != j or low < base or high < mass or high < low
                              for (i, low, high), (j, base, mass) in zip(steps, required)):
        raise RuntimeError("invalid descending wall contributions")
    for (_, x, y), (a, b) in zip(unit, [(367267, 749035), (67943, 121200), (4671, 6094)]):
        if x < a or y < b or y < x:
            raise RuntimeError("invalid constant wall contributions at one")
    if any(t < r for (_, _, t), (_, _, r) in zip(steps, unit)):
        raise RuntimeError("descending walls lost mass")

    # Reconcile the walls used for score feasibility and probability.
    def profiles(name):
        return [s for s in output[name].splitlines() if s.startswith(b"Rival profile ")]

    labels = profiles("rivals")
    if (len(labels) != 6 or labels != profiles("groups") or
            [s.split()[2:4] for s in labels] !=
            [[str(i).encode(), str(j).encode()] for i in range(2) for j in range(1, 4)]):
        raise RuntimeError("inconsistent short-cut walls")

    # The disjoint additions through four use the joint lower walls
    # at absolute times 1.5 +/- r. Check the whole shift interval.
    for j, line in enumerate(labels[3:]):
        h, _, *steps = map(int, line.split()[4:])
        if h > 50 or len(steps) % 2:
            raise RuntimeError("invalid early dip or wall profile")
        for i in range(5):
            left = (105, 150, 175)[j] if i <= 2 else 0
            right = (95 if i == 0 else 85 if i <= 2 else 60, 150 if i <= 2 else 120, 175)[j]
            for start, cap in ((140-10*i, left), (150+10*i, right)):
                if not cap:
                    continue
                prev = 100+h
                if start < prev:
                    raise RuntimeError("missing short-cut wall")
                for end, height in zip(steps[::2], steps[1::2]):
                    if end <= prev or (max(start, prev) < min(start+10, end) and height < cap):
                        raise RuntimeError("insufficient wall for earlier crossings")
                    prev = end
                if prev < start+10:
                    raise RuntimeError("short-cut wall ends too soon")

    def short_rows(name, floors):
        lines = [s for s in output["rivals"].decode().splitlines() if s.startswith(name + " level ")]
        weights = [int(s.split()[-1]) for s in lines]
        if len(lines) != len(floors) or any(
                line != f"{name} level {j} in trillionths {value}" or value < floor
                for j, (line, value, floor) in enumerate(zip(lines, weights, floors), 1)):
            raise RuntimeError("invalid short-cut contributions")
        return weights

    two = short_rows("Two", (2707294252, 499473385, 53261373))
    joint = short_rows("Joint", (2806169896, 926578855, 325695677))
    arms = rows("arms", "Movable dip, level and trillionths:", 2)
    outside = rows("arms", "Outside the lattice cells, level and trillionths:", 2)
    simultaneous = rows("arms", "All 32 levels on one event, units of 1e-18:", 1)
    minima = (440252290, 386261882, 327535006, 268706163, 214873805, 165792725,
              120738916, 72645124, 46898769, 31266104, 22065427, 15421791, 10086717,
              3865270, 2442611, 1487486, 903903, 522147, 309160, 174716, 101708,
              58690, 31837, 17397, 9481, 5221, 2699, 1401, 668)
    other = (151387360, 110722521, 78335292, 53055069, 36996912, 23980103, 15198864)
    for table, floors in ((arms, minima), (outside, other)):
        if [j for j, _ in table] != list(range(4, 4 + len(floors))) or any(
                z < bound for (_, z), bound in zip(table, floors)):
            raise RuntimeError("incomplete movable dip contributions")
    if len(simultaneous) != 1 or simultaneous[0][0] < 5829:
        raise RuntimeError("missing simultaneous crossing")
    previous = rows("arms", "Crossings through four, level and trillionths:", 2)
    block = rows("arms", "Crossings three through eight, trillionths:", 1)
    if ([j for j, _ in previous] != [1, 2, 3] or
            any(z < floor or z > arms[0][1] for (_, z), floor in
                zip(previous, (719799, 46716341, 141393214)))):
        raise RuntimeError("invalid earlier crossing contributions")
    if len(block) != 1 or not 93295951 <= block[0][0] <= arms[4][1]:
        raise RuntimeError("invalid crossing of levels three through eight")
    low_caps = rows("low_caps", "Outside all tilted walls, level and units of 1e-18:", 2)
    floors = (10346, 91394, 76565, 184084, 96161, 336168, 414103, 278009, 67518,
              13876, 47082, 11695, 3354)
    if [j for j, _ in low_caps] != list(range(1, 14)) or any(
            z < bound for (_, z), bound in zip(low_caps, floors)):
        raise RuntimeError("missing crossings outside the tilted walls")
    weighted = sum(pair[:40]) + 4 * sum(pair[40:62]) + 8 * sum(pair[62:])
    weighted += sum((b - a + 1) * mass for a, b, mass in extra)
    mean = Fraction(361, 1200) + Fraction(weighted, 304 * 10**9)
    if levels < 189344095 or mean <= Fraction(".3241803"):
        raise RuntimeError(f"combined bounds too low ({levels} billionths, mean {mean})")

    # Integrate lower tail bounds in decreasing order. A surviving mass
    # at a larger budget also works at every smaller budget.
    budgets = {3000*j for j in range(1, 21)}
    for k in range(1, 91):
        w = 12000*k*k
        budgets.add(w//48**2 if w <= 6859*48**2 else isqrt(4*6859*w//48**2-1)-6859)
    def read_budgets(name):
        grid = [r.split() for r in output[name].decode().splitlines()]
        if (len(grid) != len(budgets) or
                any(len(r) != 5 or r[:4] != [name, str(x), "in", "billionths"]
                    for x, r in zip(sorted(budgets), grid))):
            raise RuntimeError("invalid integration budgets")
        table = {int(r[1]): int(r[-1]) for r in grid}
        if not all(0 < p <= 10**9 for p in table.values()):
            raise RuntimeError("invalid integral probabilities")
        return table

    one, both = read_budgets("integral"), read_budgets("depth-mean")
    if (any(one[3000*j] != p for j, p in enumerate(dual, 1)) or
            any(one[3000*j] > p for j, p in enumerate(dense, 1)) or
            any(both[3000*j] > p for j, p in enumerate(depth, 1))):
        raise RuntimeError("coarse and fine rows disagree")
    values = {x: max(one[x], both[x]) for x in budgets}
    # The two scalar events can overlap. Compare only after adding
    # to each the location terms proved disjoint from that event.
    initial = [max(values[3000*j], a+b, c+d) for j, (a,b,c,d) in enumerate(
        zip_longest(dense, locations, depth, placed, fillvalue=0), 1)]
    last = (243086, 129009, 67834, 34494, 17252, 8287, 4024, 1745, 726)
    if (initial[2] < 47649391 or initial[7] < 3246573 or
            any(both[3000*j] < p for j, p in enumerate(last, 12))):
        raise RuntimeError("insufficient upper levels")
    lower = sum(initial)
    # The six-level witness is part of row eight and the all-level
    # witness is part of row 32. Neither earns additional credit here.
    if 1000*lower + 6*106434000000 < 10**12:
        raise RuntimeError("one-level sufficient condition failed")
    combined = 1000*lower + sum(joint) + sum(z for _, z in previous + arms + outside)
    # Add at the original precision, then round down to trillionths.
    combined += sum(p for _, p in low_caps) // 10**6
    if (1000*initial[2] + joint[2] + previous[2][1] < 48116479891 or
            1000*initial[7] + arms[4][1] + outside[4][1] < 3498443717 or
            lower < 361401513 or combined < 368250942018 or
            combined + reversals[0][0] < 368250981234 or
            1000*initial[0]+two[0] < 165420699252 or 1000*initial[1]+two[1] < 85166826385):
        raise RuntimeError("combined level bounds too low")

    def integrate(levels):
        table = {x: 1000*p for x, p in values.items()}
        for j, p in enumerate(levels, 1):
            table[3000*j] = max(p, table.get(3000*j, 0))
        weight = mass = 0
        for x in sorted(table, reverse=True):
            # Each increase is credited throughout [0,x] in grid units.
            if table[x] > mass:
                weight += x*(table[x]-mass)
                mass = table[x]
        return Fraction(361, 1200) + Fraction(weight, 45600 * 10**12)

    levels = [1000*p for p in initial]
    bounds = [integrate(levels)]
    two_levels = levels.copy()
    for j, (a, b) in enumerate(zip(two, joint)):
        two_levels[j] += a
        levels[j] += b
    bounds.append(integrate(two_levels))
    levels.extend([0] * (32-len(levels)))
    for j, p in previous + arms + outside:
        levels[j-1] += p
    levels[0] += reversals[0][0]
    bounds.append(integrate(levels))
    if any(x <= Fraction(y) for x, y in zip(bounds, ('0.3321334', '0.3321705', '0.3322843'))):
        raise RuntimeError(f"insufficient integrated means {bounds}")


def batch(pool, tasks):
    def timed(name, task):
        start = monotonic()
        result = task()
        print(f"  ok  {name}  {monotonic() - start:.1f}s", flush=True)
        return result

    pending = {pool.submit(timed, name, task): name for name, task in tasks.items()}
    try:
        return {pending[f]: f.result() for f in as_completed(pending)}
    finally:
        for future in pending:
            future.cancel()


def verify(tmp, pool, quick, jobs):
    flags = {"check-local-scan": ["-DMESH=32"] if quick else [],
             "check-local-halves": ["-march=native"],
             "check-local-strips": ["-fsanitize=undefined", "-fno-sanitize-recover=all"],
             "check-local-rivals": ["-Wall", "-Wextra"],
             "local-triples": ["-Wall", "-Wextra"]}
    for stem in ("bridge", "counts", "diagram", "distance", "exchange", "extension", "groups",
                 "minima", "order", "predict", "renewal", "states", "survival", "variance"):
        flags["local-" + stem] = ["-Wall", "-Wextra"]
    builds = {"build " + stem: partial(run, "g++", "-std=c++17", "-O3", *options,
                                      stem + ".cpp", "-o", tmp / stem)
              for stem, options in flags.items()}
    builds["build relaxed scan"] = partial(
        run, "g++", "-std=c++17", "-O3", "-DRELAXED", "check-local-scan.cpp",
        "-o", tmp / "relaxed-scan")
    batch(pool, {"entries": partial(run, PYTHON, ORACLE / "check_entries.py"), **builds})

    halves = tmp / "check-local-halves"
    tasks = {"dual": partial(run, halves, "dual", diagnostic=b"dual 3 in billionths")}
    if quick:
        tasks["shared bridges"] = partial(run, PYTHON, "check-local-sharing.py", "--bridges",
                                           diagnostic=b"Bridge union check in millionths: 113718")
        tasks["short-cut sample"] = partial(run, tmp / "check-local-rivals", "--third",
                                             diagnostic=b"Joint level 3 in trillionths 325695677")
        tasks["movable dip scores"] = partial(run, PYTHON, "check-local-arms.py", "--geometry",
                                            diagnostic=b"All score comparisons passed")
        tasks["central 1"] = partial(run, halves, "central", "1", "1",
                                     diagnostic=b"central 1 in billionths")
    else:
        tasks["low_caps"] = partial(run, PYTHON, "check-local-arms.py", "--outside")
        tasks["rivals"] = partial(run, tmp / "check-local-rivals")
        tasks["pair"] = partial(run, halves, "pair")
        tasks["ceiling"] = partial(run, halves, "ceiling", diagnostic=b"ceiling after 4 in millionths")
        tasks["integral"] = partial(run, halves, "integral")
        tasks["dense"] = partial(run, halves, "dense")
        tasks["locations"] = partial(run, halves, "locations")
        for name in ("depth", "depth-mean", "depth-locations"):
            tasks[name] = partial(run, halves, name)
        tasks["strips"] = partial(run, tmp / "check-local-strips")
        for name in BOUNDS:
            tasks[name] = partial(run, PYTHON, f"check-{name}.py")
        for name in LOCAL:
            tasks[name] = partial(run, PYTHON, f"check-local-{name}.py")
        tasks["central"] = partial(run, halves, "central")
        tasks["global regression"] = partial(run, PYTHON, "global-regression.py")
    tasks["ordered minima replay"] = partial(run, PYTHON, "strip-e.py", "strip-validation.txt",
                                             diagnostic=b"millionths -83809")
    small = ["--small"] if quick else []
    numerator = b"sum=5207941623226597862400 " if quick else b"sum=9980386808699224727730240000 "
    tasks["binary walks"] = partial(run, tmp / "local-diagram", *small, diagnostic=numerator)
    tasks["sign predictors"] = partial(run, tmp / "local-predict", *small,
                                       diagnostic=b"t=16 histograms=8 passed=0")
    for stem, message in (("bridge", b"Bridge checks passed"),
                          ("counts", b"Count bounds passed"),
                          ("exchange", b"Pairwise checks passed"),
                          ("distance", b"Distance checks passed"),
                          ("extension", b"Extension checks passed"),
                          ("groups", b"k=7 exact power"),
                          ("minima", b"Cell minimum checks passed"),
                          ("order", b"Order checks passed"),
                          ("states", b"Conditional marks passed"),
                          ("survival", b"Survivor centre checks passed"),
                          ("variance", b"Block variance checks passed"),
                          ("renewal", b"120 exhaustive checks passed")):
        tasks["local " + stem] = partial(run, tmp / ("local-" + stem), "--check", diagnostic=message)
    tasks["pressure matrix"] = partial(run, PYTHON, "check-local-pressure.py",
                                       diagnostic=b"Pressure matrix checks passed")
    tasks["finite scores"] = partial(run, PYTHON, "check-finite-scores.py",
                                     diagnostic=b"512 upper cap cost in millionths")
    tasks["endpoint envelopes"] = partial(
        run, PYTHON, "check-endpoint-envelope.py", *(["--quick"] if quick else []),
        diagnostic=b"Endpoint envelopes passed 16 3009" if quick else b"Endpoint envelopes passed 512 96257")
    tasks["common cut sampling"] = partial(
        run, PYTHON, "check-cut-confidence.py", "--check",
        diagnostic=b"Interval paths and limited independence checks passed")
    tasks["common cut"] = partial(run, tmp / "check-local-scan",
                                  diagnostic=b"or at least 179868 " if quick else b"or at least 253020 ")
    tasks["relaxed scan"] = partial(run, tmp / "relaxed-scan",
                                    diagnostic=b"or at least 9370692 ")
    tasks["periodic repair"] = partial(
        run, PYTHON, "check-periodic-filter.py", *(["--check"] if quick else []),
        diagnostic=(b"Periodic repair checks passed" if quick else
                    b"Periodic transfer ratio in millionths at most 781037"))
    tasks["cut insertion"] = partial(run, PYTHON, "check-cut-insertion.py",
                                     diagnostic=b"Exponential sum in millionths at most 982596")
    tasks["cell partitions"] = partial(run, PYTHON, "check-product-leaves.py",
                                       diagnostic=b"Product partition bounds passed")
    tasks["cyclic covariance"] = partial(run, PYTHON, "check-banded-filter.py",
                                         *(["--check"] if quick else []),
                                         diagnostic=(b"523 cyclic terms passed" if quick else
                                                     b"Residual in millionths at most"))
    tasks["squared norm"] = partial(run, PYTHON, "check-local-filter.py",
                                    diagnostic=b"Squared norm checks passed")
    tasks["vector bounds"] = partial(run, PYTHON, "check-local-vectors.py",
                                     diagnostic=b"Height menu and one-vector comparisons passed")
    tasks["range labels"] = partial(run, PYTHON, "check-local-cylinders.py",
                                    diagnostic=b"32 64 17/2000")
    tasks["three-bin noise"] = partial(run, PYTHON, "check-three-noise.py",
                                       diagnostic=b"Noise excess lower bound in millionths")
    tasks["displacement"] = partial(run, PYTHON, "check-displacement.py",
                                    diagnostic=b"Signed displacement check passed")
    tasks["tilted dips"] = partial(run, PYTHON, "check-local-slopes.py",
                                   diagnostic=b"Tilted sum from 8")
    tasks["three rigid phases"] = partial(run, PYTHON, "check-local-mixture.py", "--thirds",
                                           diagnostic=b"7847616")
    if not quick:
        tasks["second-order norm"] = partial(run, PYTHON, "check-local-filter.py", "--order-two",
                                             diagnostic=b"Second-order checks passed")
        tasks["four rigid phases"] = partial(run, PYTHON, "check-local-mixture.py",
                                              diagnostic=b"7705355")
    tasks["overlap"] = partial(lattice, tmp, quick, True)
    tasks["triples and levels"] = partial(lattice, tmp, quick, False)
    for name in ("score", "geometry"):
        tasks[name] = partial(run, "node", f"check-local-{name}.js")
    tasks["global reports and negative controls"] = partial(global_reports, tmp)
    tasks["assertions and invalid inputs"] = partial(guard_tests, tmp)
    results = batch(pool, tasks)
    check_depth_four(results["triples and levels"], results["overlap"], quick)
    if not quick:
        check_sums(results)
        # This driver shares its expensive setup across seven independent cases.
        print(f"Checking half-window bounds with {jobs} workers", flush=True)
        cmd = [PYTHON, "check-half-bridge.py", "--jobs", str(jobs)]
        count = 0
        with subprocess.Popen(cmd, cwd=SIM, stdout=subprocess.PIPE, text=True) as process:
            for line in process.stdout:
                if line.startswith("Half-window comparison"):
                    count += 1
                    print(f"  half-bridge {count}/7  {line.strip()}", flush=True)
        if process.returncode or count != 7:
            raise RuntimeError(f"half-bridge exited {process.returncode} after {count} cases")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["quick", "full"], nargs="?", default="quick")
    parser.add_argument("--jobs", type=int, default=4, help="parallel checks (default 4)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not __debug__:
        parser.error("assertions required, run without -O or PYTHONOPTIMIZE")
    start = monotonic()
    print(f"Brownian gap {args.mode} checks with {args.jobs} workers", flush=True)
    try:
        with TemporaryDirectory(prefix="verify-gap-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
            verify(Path(tmp), pool, args.mode == "quick", args.jobs)
    except (RuntimeError, OSError) as error:
        sys.exit(f"FAILED  {error}")
    print(f"Passed {args.mode} checks in {monotonic() - start:.1f}s")


if __name__ == "__main__":
    main()
