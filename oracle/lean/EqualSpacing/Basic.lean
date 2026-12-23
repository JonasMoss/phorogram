module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! # The walk with normal steps: maximum, range and swept set

The steps are z_j √(g_j), where z_1, ..., z_m are independent standard normal numbers. So the walk
is Brownian motion seen at times with the gaps g_1, ..., g_m. -/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
@[expose] public section
namespace OracleCount.EqualSpacing

/-- The law of m independent standard normal numbers. -/
abbrev noise (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The walk S_0 = 0, S_k = √g_1 z_1 + ... + √g_k z_k, for k = 0, ..., m. -/
def walk {m : ℕ} (g z : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.partialSum fun j => √(g j) * z j

/-- F(g_1, ..., g_m) = E max(S_0, S_1, ..., S_m), the mean maximum of Brownian motion seen at the
times 0, g_1, g_1 + g_2, ..., g_1 + ... + g_m. -/
def meanMax {m : ℕ} (g : Fin m → ℝ) : ℝ := ∫ z, ⨆ k, walk g z k ∂noise m

/-- The mean length of the union of the sets B - S_0, B - S_1, ..., B - S_m. This is the set of
starting points from which the walk visits B. -/
def meanSwept (B : Set ℝ) {m : ℕ} (g : Fin m → ℝ) : ℝ :=
  ∫ z, volume.real {x | ∃ k, x + walk g z k ∈ B} ∂noise m

variable {m : ℕ}

@[simp] theorem walk_zero (g z : Fin m → ℝ) : walk g z 0 = 0 := Fin.partialSum_zero _

/-- After the first step the walk starts afresh, with the gaps and the noise shifted by one. -/
theorem walk_succ (g z : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    walk g z k.succ = √(g 0) * z 0 + walk (Fin.tail g) (Fin.tail z) k :=
  Fin.partialSum_succ' _ _

@[fun_prop] theorem measurable_walk (g : Fin m → ℝ) (k : Fin (m + 1)) :
    Measurable fun z => walk g z k := by
  induction k using Fin.induction with
  | zero => simp only [walk_zero]; exact measurable_const
  | succ k ih =>
    simp only [walk, Fin.partialSum_succ] at ih ⊢
    fun_prop

end OracleCount.EqualSpacing
