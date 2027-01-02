module

public import PseudoRegular.ContactShift
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

variable {r upper : Bool} {N x η ε δ : ℝ} {X v : Path}
variable {τ : ℝ} {K k : ℕ} {W : ℝ → ℝ} {B : Bins} {Z : Set ℝ}

theorem contactTile_visit (hτ : 0 < τ) (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hk : k < K)
    (hX : ∀ u : I, X u = (√τ)⁻¹ * (W (k*τ+τ*u.val) - W (k*τ)))
    (hx : |(W (k*τ) - mergeCurve B W (k*τ))/√τ - x| ≤ 3*δ)
    (ho : ∀ t ∈ Icc (k*τ) (k*τ+τ),
      |mergeCurve B W t - mergeCurve B W (k*τ)| ≤ δ*√τ) :
    thinVisit (thinTile (pathContact W B (K*τ)) 0 τ k) ≤ visitScore x X := by
  rw [contactTile_eq B x hτ hk hX]
  have he (f : ℝ → ℝ) (Z : Set ℝ) : thinVisit (f '' Z) = thinVisit Z := by
    unfold thinVisit
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (Set.image_nonempty.mp h1)).elim
    · exact (h1 (h2.image _)).elim
    rfl
  rw [he]
  exact visitScore_bound ((contactShift_norm hτ hδ hx ho).trans (by linarith))

theorem contactTile_score (r : Bool) (B : Bins) (x : ℝ)
    (hN : 0 < N) (hτ : 0 < τ) (hk : k < K)
    (hX : ∀ u : I, X u = (√τ)⁻¹ * (W (k*τ+τ*u.val) - W (k*τ))) :
    thinCost r ((τ/N)^3) (thinTile (pathContact W B (K*τ)) 0 τ k) / (τ/N)^(5/2:ℝ) =
      √τ * thinLocal r N (ContinuousMap.const I x + X - contactShift B W τ k x) := by
  rw [contactTile_eq B x hτ hk hX, thinCost_tile_scale r hN hτ]

/-- Comparison on one well-approximated tile. The slope hypothesis
enters only for the upper bound with run charges. -/
theorem contactTile_bound (r upper : Bool) (hN : 0 < N) (hτ : 0 < τ) (hδ : 0 < δ)
    (hk : k < K)
    (hX : ∀ u : I, X u = (√τ)⁻¹ * (W (k*τ+τ*u.val) - W (k*τ)))
    (hx : |(W (k*τ) - mergeCurve B W (k*τ))/√τ - x| ≤ 3*δ)
    (ho : ∀ t ∈ Icc (k*τ) (k*τ+τ),
      |mergeCurve B W t - mergeCurve B W (k*τ)| ≤ δ*√τ)
    (hl : r = true → upper = true → ∀ s ∈ Icc (k*τ) (k*τ+τ), ∀ t ∈ Icc (k*τ) (k*τ+τ),
      |mergeCurve B W s - mergeCurve B W t| ≤ δ/√τ * |s-t|) :
    let C := thinCost r ((τ/N)^3)
      (thinTile (pathContact W B (K*τ)) 0 τ k) / (τ/N)^(5/2:ℝ)
    let V := √τ * envScore r upper N (4*δ) x X
    if upper then C ≤ V else V ≤ C := by
  dsimp only
  rw [contactTile_score r B x hN hτ hk hX]
  have hn := contactShift_norm hτ hδ hx ho
  cases upper
  · exact mul_le_mul_of_nonneg_left (thinEnv_lower_admit hN hn) (sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_left (thinEnv_upper_admit hN ?_) (sqrt_nonneg _)
  cases r
  · exact hn
  exact contactShift_small hτ hδ hn (hl rfl rfl)

end OracleCount.PseudoRegular
