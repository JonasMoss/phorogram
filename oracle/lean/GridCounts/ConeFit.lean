module
public import GridCounts.ConeEnergy
public import GridCounts.ConeTarget
public import GridCounts.ConeComparator

/-! Normalized target and bin costs for Lemma 1 of ratio-one-general.md.
Only differences on the fitted interval enter. One can continue q outside
the interval by lines of the reference slope. W is the centred cumulative
path after subtraction of the integrated target error and an affine term. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def energy (W q : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (W b - W a)^2 / (b-a) + targetBias q a b

def fee (W q : ℝ → ℝ) (price a b : ℝ) : ℝ := energy W q a b + price

structure NearLine (q : ℝ → ℝ) : Prop where
  cont : Continuous q
  slope : ∃ s : ℝ, |s| = 1 ∧ ∀ a b : ℝ, |q b - q a - s*(b-a)| ≤ |b-a|/10^13

/-- The guard on an exterior bin is tested from a site near the
midpoint of each buffer. The quadratic term allows small changes of target. -/
def Guards (S : Set ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ r ∈ S, (|r+128| ≤ 1 ∨ |r-129| ≤ 1) →
    ∀ z ∈ S, |W z-W r| ≤ 64 + 2*|z-r| + (z-r)^2/1000

end OracleCount.GridCone
