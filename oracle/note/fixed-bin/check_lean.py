"""Check the Lean imports proposed in README.md, without adding Lake dependencies.

Run under 'lake env' with paths to the two Git clones. Read only the pinned
blobs. As with any Lean build, run this only for sources you trust.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

UML = "5f260529b7165213b7b88b2cf70146c4487faca9"
EP = "4e877e526d31a52bf60042dcdfa171d808966210"

IMPORTS = """HistogramAIC.Sample
HaarRisk.KnotPassage
Penalised.EmpiricalKMT
PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
Mathlib.Analysis.Calculus.ImplicitContDiff
Mathlib.Analysis.Analytic.IsolatedZeros
Mathlib.MeasureTheory.Measure.Prokhorov
Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
Asymptotics.Basic.MovingArgmax
Asymptotics.Basic.ApproxSelector
Asymptotics.Argmax.Window
EmpiricalProcess.Statistics.ArgmaxLimits
EmpiricalProcess.Probability.GaussianArgmax""".splitlines()

DECLS = """OracleCount.Penalised.exists_density_kmt
OracleCount.Penalised.dkw
OracleCount.HistogramAIC.Linear.field_law
OracleCount.HistogramAIC.Linear.score_eq
OracleCount.HistogramAIC.Linear.exists_fit
OracleCount.Knot.ListGap.passage
TauCeti.Probability.IsFilteredPreBrownianReal.measure_le_processRunningMax_eq_abs
ContDiffAt.contDiffAt_implicitFunction
ContDiffAt.eventually_apply_eq_iff_implicitFunction
ContDiffAt.analyticAt
AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff
AnalyticAt.frequently_zero_iff_eventually_zero
Asymptotics.exists_measurable_argmax_on_compact
Asymptotics.ApproxSelector.exists_rule
Asymptotics.MovingArgmax.tendsto_report
Asymptotics.MovingArgmax.inDistribution_of_subseq_couplings
Asymptotics.Argmax.marked_winner
Asymptotics.Argmax.marked_window_argmax
Asymptotics.Argmax.window_argmax
EmpiricalProcess.GaussianArgmax.ae_eq_of_isMax_add
EmpiricalProcess.ArgmaxLimits.weakConv_localCrit_argmax_add_drift
EmpiricalProcess.ArgmaxLimits.weakConv_cubeRoot_argmax
EmpiricalProcess.weakConv_iff_tendstoInDistribution""".splitlines()


def adapt(name, source):
    """The few compatibility edits for these exact revisions of the libraries."""
    if name.startswith("EmpiricalProcess."):
        # Phorogram uses modules. Retain the original visibility of imports and definitions.
        lines = source.splitlines()
        last = max(i for i, line in enumerate(lines) if line.startswith("import "))
        lines = ["public " + s if s.startswith("import ") else s for s in lines]
        if name == "EmpiricalProcess.Weak.LInfty":
            lines.insert(last + 1, "import Mathlib.Tactic")  # positivity on a finite sum
            last += 1
        lines.insert(last + 1, "@[expose] public section")
        return "module\n" + "\n".join(lines) + "\n"
    if name == "Asymptotics.Basic.MovingArgmax":
        return source.replace("· apply congrArg Tendsto\n    funext j", "· funext j")
    if name == "Asymptotics.Argmax.Window":
        # v4.37 uses Measure.toProbabilityMeasure in TendstoInDistribution.
        source = source.replace(
            "  convert h.tendsto using 3\n  exact congrArg 𝓝 (Subtype.ext he.symm)",
            "  have := h.aemeasurable_limit\n"
            "  rw [← (Measure.toProbabilityMeasure_inj _ _).mpr he]\n  exact h.tendsto")
        source = source.replace("ProbabilityMeasure.coe_mk,Measure.map_id",
                                "Measure.coe_toProbabilityMeasure,Measure.map_id")
        source = source.replace("(⟨(L : Measure E).map id,inferInstance⟩ : ProbabilityMeasure E)=L",
                                "((L : Measure E).map id).toProbabilityMeasure = L")
    return source


def probe(root, uml, ep):
    env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + os.environ["LEAN_PATH"])
    built = set()

    def build(name):
        if name in built:
            return
        options = ["-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
        if name.startswith("Asymptotics."):
            repo, prefix = uml, UML + ":dev/lean/"
        elif name.startswith("EmpiricalProcess."):
            repo, prefix = ep, EP + ":"
            options.append("-DautoImplicit=false")
        else:
            return  # Lake supplies Phorogram and Mathlib.
        path = name.replace(".", "/") + ".lean"
        source = subprocess.check_output(["git", "-C", repo, "show", prefix + path], text=True)
        for dep in re.findall(r"^(?:public )?import ([\w.]+)", source, re.M):
            build(dep)
        file = root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(adapt(name, source))
        print("Checking", name, flush=True)
        subprocess.run(["lean", *options, "-R", root, "-o", file.with_suffix(".olean"), file],
                       check=True, env=env)
        built.add(name)

    for name in IMPORTS:
        build(name)
    commands = ["module"] + ["import " + name for name in IMPORTS]
    # Sign and compactified exponent, including exact hits.
    commands += ["open MeasureTheory TopologicalSpace",
                 "#synth CompactSpace (ProbabilityMeasure (Bool × Set.Icc (0:ℝ) 1))",
                 "#synth MetrizableSpace (ProbabilityMeasure (Bool × Set.Icc (0:ℝ) 1))"]
    commands += ["#print axioms " + name for name in DECLS]
    result = subprocess.run(["lean", "--stdin"], input="\n".join(commands) + "\n",
                            text=True, stdout=subprocess.PIPE, env=env)
    print(result.stdout)
    result.check_returncode()
    reports = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", result.stdout))
    for name in DECLS:
        if name not in reports or set(re.split(r",\s*", reports[name])) - {
                "propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(f"Missing or unexpected axiom report for {name}")
    print(f"OK, {len(built)} external modules and {len(DECLS)} axiom reports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("univariateML", type=Path)
    parser.add_argument("empirical_process", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        probe(Path(folder), args.univariateML, args.empirical_process)
