module

public import VarLower.Main
public import TameBins.NormalLimitAll
public import TameBins.NormalPlainNamed
public import TameBins.RestAll
import Mathlib.Tactic

/-!
# The variance of the number of bins: the lower bound

`variance_lower` is the statement. The number `v` in it is the variance in the normal limit, and the
theorem says so: the same `v` serves in `HasNormalLimit` for all densities in `Shape`, which contains
all densities that are definable in an o-minimal structure.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace VarLower
open TameBins TameBins.Normal

variable {f : ℝ → ℝ}

/-- One number `v` is the variance in the windows and in the normal limit. -/
theorem common : ∃ v : ℝ≥0, 0 < v ∧ WindowNormal v ∧
    ∀ f D, Shape f → IsDomain f D → HasNormalLimit v f D := by
  obtain ⟨v, hv, hW⟩ := window_normal
  exact ⟨v, hv, hW, fun f D hf hD => hasNormalLimit_of_rest hW hf.density hD fun K J hJ =>
    Rest.restSmall_of_arms Rest.armSmall FlatPiece.flat_compare f D hf hD K J hJ⟩

/-- If `f` has two continuous derivatives near almost every point with `f' ≠ 0`, nothing is lost. -/
theorem slope_mass (h : ∀ᵐ x ∂law f, deriv f x ≠ 0 → ContDiffAt ℝ 2 f x) :
    (law f).real (slopeSet f) = slopeMass f := by
  refine measureReal_congr ?_
  filter_upwards [h] with x hx
  exact ⟨fun h => h.2, fun h => ⟨hx h, h⟩⟩

/-- **The lower bound for the variance.** There is a number `v > 0`, the one of the normal limit,
with the following property. Let `f` be any density on the line that has two continuous derivatives
near almost every point with `f' ≠ 0`. Then the variance of the least number of bins of a best histogram is
at least `(v - o(1)) P(f'(X) ≠ 0) n`, and so is that of the greatest number. -/
theorem variance_lower : ∃ v : ℝ≥0, 0 < v ∧
    (∀ f D, Shape f → IsDomain f D → HasNormalLimit v f D) ∧
    ∀ f D, Density f → IsDomain f D → (∀ᵐ x ∂law f, deriv f x ≠ 0 → ContDiffAt ℝ 2 f x) →
      ∀ c < v * slopeMass f, ∀ᶠ n : ℕ in atTop,
        c * n ≤ Var[fun X => (least f D X : ℝ); samples f n] ∧
        c * n ≤ Var[fun X => (greatest f D X : ℝ); samples f n] := by
  obtain ⟨v, hv, hW, h⟩ := common
  exact ⟨v, hv, h, fun f D hf hD hs c hc => lower hW hf hD (by rwa [slope_mass hs])⟩

/-- **The same for every density**, with the probability of the points near which `f` has two
continuous derivatives and at which `f' ≠ 0`. -/
theorem variance_lower_all : ∃ v : ℝ≥0, 0 < v ∧
    (∀ f D, Shape f → IsDomain f D → HasNormalLimit v f D) ∧
    ∀ f D, Density f → IsDomain f D →
      ∀ c < v * (law f).real {x | ContDiffAt ℝ 2 f x ∧ deriv f x ≠ 0}, ∀ᶠ n : ℕ in atTop,
        c * n ≤ Var[fun X => (least f D X : ℝ); samples f n] ∧
        c * n ≤ Var[fun X => (greatest f D X : ℝ); samples f n] := by
  obtain ⟨v, hv, hW, h⟩ := common
  exact ⟨v, hv, h, fun f D hf hD c hc => lower hW hf hD hc⟩

end VarLower
