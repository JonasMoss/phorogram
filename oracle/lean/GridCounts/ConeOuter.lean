module

public import GridCounts.ConeTube
public import PseudoRegular.SegmentLaw
import Mathlib.Tactic

/-!
# Three continuous windows for the guard event

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The central event
uses only a fixed window. Each exterior condition uses displacements
from its endpoint adjacent to that window.
-/

open MeasureTheory ProbabilityTheory Set OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)

def leftGuard (d : ℝ) : Set Path :=
  {x | ∀ v : unitInterval, |x v - x 1| ≤ 20 + d*(1-v.val)}

def rightGuard (d : ℝ) : Set Path :=
  {x | ∀ v : unitInterval, |x v| ≤ 20 + d*v.val}

theorem leftGuard_closed (d : ℝ) : IsClosed (leftGuard d) := by
  simp only [leftGuard, ofPred_forall]
  exact isClosed_iInter fun v => isClosed_le (by fun_prop) continuous_const

theorem rightGuard_closed (d : ℝ) : IsClosed (rightGuard d) := by
  simp only [rightGuard, ofPred_forall]
  exact isClosed_iInter fun v => isClosed_le (by fun_prop) continuous_const

def clamped : ℝ → unitInterval := projIcc 0 1 zero_le_one

/-- On the central window convert the normalized sample times back to
[-256,257], subtracting the height at coordinate zero. -/
def centerPath (x : Path) (z : ℝ) :=
  x (clamped ((z+256)/513)) - x (clamped (256/513))

def centerTube : Set Path :=
  {x | ∃ t, StrictTube (Icc (-256) 257) (centerPath x) t}

end OracleCount.GridCone
