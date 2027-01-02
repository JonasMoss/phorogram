module
public import Penalised.BoundaryHeight
import Mathlib.Tactic

/-! Aggregate the boundary noise envelopes without assuming independence. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

theorem boundary_tail {f : ℝ → ℝ} {n : ℕ} {w K ε : ℝ} {Z : Finset ℝ}
    (hf : H1Density f) (hn : 0 < n) (he : 0 < ε)
    (hs : ∀ z ∈ Z, ∃ U : (Fin n → ℝ) → ℝ,
      Integrable (fun X => (U X)^2) (iidLaw (densLaw f) n) ∧
      (∫ X, (U X)^2 ∂iidLaw (densLaw f) n) ≤ K*w/n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, BoundaryNoise X f w z (U X)) :
    (iidLaw (densLaw f) n).real {X | ¬ ∃ U : ℝ → ℝ,
      (∀ z ∈ Z, BoundaryNoise X f w z (U z)) ∧ n*(∑ z ∈ Z, (U z)^2) ≤ ε} ≤
    K*(w*Z.card)/ε := by
  have := hf.prob
  let μ := iidLaw (densLaw f) n
  choose! U hi hb ha using hs
  let T := fun X => (n:ℝ) * ∑ z ∈ Z, U z X ^ 2
  have hI : Integrable T μ := (integrable_finsetSum _ hi).const_mul _
  have hN : 0 ≤ᵐ[μ] T := ae_of_all _ fun _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hall : ∀ᵐ X ∂μ, ∀ z ∈ Z, BoundaryNoise X f w z (U z X) :=
    (ae_ball_iff Z.countable_toSet).mpr ha
  refine le_trans (b := μ.real {X | ε ≤ T X}) ?_ ?_
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hall] with X hX
    intro hbad
    exact le_of_not_ge fun h => hbad ⟨fun z => U z X, hX, h⟩
  rw [le_div_iff₀ he,mul_comm]
  apply (mul_meas_ge_le_integral_of_nonneg hN hI ε).trans
  unfold T
  rw [integral_const_mul, integral_finsetSum _ hi]
  calc
    _ ≤ n * ∑ _z ∈ Z, K*w/n :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (Nat.cast_nonneg _)
    _ = K*(w*Z.card) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      field_simp

end OracleCount.Penalised
