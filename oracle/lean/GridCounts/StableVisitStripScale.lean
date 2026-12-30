module
public import GridCounts.StableScale
import Mathlib.Tactic

/-! # The width of the candidate strip in Gaussian units

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A bounded multiple of a squared microscopic width is small relative
to the standard deviation of a lattice increment.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem visit_strip_scale {κ Q : ℝ} (hκ : 0 < κ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), 8*(Q/((1/u)^((1:ℝ)/5))^2)^2 ≤ κ*√u := by
  filter_upwards [stable_large_scale.eventually_ge_atTop 1,
    stable_large_scale.eventually_ge_atTop (64*Q^4/κ^2),self_mem_nhdsWithin]
    with u h₁ h₂ hu
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := zero_lt_one.trans_le h₁
  have h₃ : 64*Q^4 ≤ t^3*κ^2 := by
    have h₄ := (div_le_iff₀ (sq_pos_of_pos hκ)).mp h₂
    have h₅ := mul_le_mul_of_nonneg_right
      (le_self_pow₀ h₁ (by decide : 3 ≠ 0)) (sq_nonneg κ)
    exact h₄.trans h₅
  have h₆ := (jump_units hu (show t = _ from rfl)).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow κ,sq_sqrt hu.le]
  change (8*(Q/t^2)^2)^2 ≤ κ^2*u
  apply le_of_mul_le_mul_right _ (show 0 < t^8 by positivity)
  convert h₃ using 1
  · field_simp
    ring
  rw [show κ^2*u*t^8 = (u*t^5)*(t^3*κ^2) by ring,h₆,one_mul]

end OracleCount.GridCone
