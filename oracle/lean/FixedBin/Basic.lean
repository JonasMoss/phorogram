module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-! The two-bin model of oracle/note/fixed-bin/README.md, “An explicit degree-six density”.
The first argument of `score` is the mass to the left of the cut. -/
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

def cuts := Set.Icc (1/10 : ℝ) (9/10)

def score (p t : ℝ) := p^2 / t + (1-p)^2 / (1-t)

def heights (p t : ℝ) : ℝ × ℝ := (p / t, (1-p) / (1-t))

def c : ℝ := -50150 + 49400000 * Real.sqrt 11 / 3267
def d : ℝ := 401000 - 395000000 * Real.sqrt 11 / 3267

def P (y : ℝ) := 1 + y^2 / 2 + y^4 * (c + d*y)
def V (y : ℝ) := (1-y^2) * P y

def F (t : ℝ) := t - V (2*t-1) / 16

def M (t : ℝ) := score (F t) t

def first : ℝ := 1/2
def second : ℝ := 11/20

end OracleCount.FixedBin
