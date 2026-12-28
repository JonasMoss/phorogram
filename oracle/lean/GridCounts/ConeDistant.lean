module
public import GridCounts.ConeOuterGuard

/-! # Distant guards on a Brownian sample

For the finite Gaussian bound in oracle/notes/ratio-one-general.md, §3,
Lemma 1. Only times at distance at least R from the central window enter
these two guards.
-/

open MeasureTheory ProbabilityTheory Set Real TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.PseudoRegular

/-- The two linear guards outside the enlarged interval about b. -/
def Distant (Y : ℝ → ℝ) (b T R : ℝ) : Prop :=
  (∀ z ∈ Icc (-b) (-256-R), |Y z - Y (-256)| ≤ 20 + (-256-z)) ∧
  (∀ z ∈ Icc (257+R) (T-b), |Y z - Y 257| ≤ 20 + (z-257))

end OracleCount.GridCone
