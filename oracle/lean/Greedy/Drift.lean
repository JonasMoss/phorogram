import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Combining a local count envelope with a drift term

The global envelope S is multiplied by the fraction min (u/T) 1. Its
32nd moment then obeys the same scale bound as the local envelope R.
There is no independence assumption between the two terms.
-/

open MeasureTheory
noncomputable section
namespace GreedyEmpirical

private theorem drift_scale {T u : ℝ} (ht : 0 < T) (hu : 0 < u) :
    (min (u/T) 1)^32 * T^16 ≤ u^16 := by
  let c := min (u/T) 1
  have hc : 0 ≤ c := le_min (by positivity) zero_le_one
  have hc' : c^2 ≤ u/T := by
    rw [sq]
    exact (mul_le_of_le_one_right hc (min_le_right _ _)).trans (min_le_left _ _)
  have h := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ ht).mp hc') 16
  rw [mul_pow, ← pow_mul] at h
  exact h

/-- The maximum construction only needs integrability of the given powers. -/
theorem drift_envelope {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {R S : Ω → ℝ} {T u M W D : ℝ} (ht : 0 < T) (hu : 0 < u) (hw : 0 ≤ W)
    (hd : 0 ≤ D) (hr : ∀ x, 0 ≤ R x) (hs : ∀ x, 0 ≤ S x)
    (hi : Integrable (fun x => R x ^ 32) μ) (hj : Integrable (fun x => S x ^ 32) μ)
    (hm : (∫ x, R x ^ 32 ∂μ) ≤ M * u^16) (hn : (∫ x, S x ^ 32 ∂μ) ≤ W * T^16) :
    ∃ Z : Ω → ℝ, (∀ x, 0 ≤ Z x) ∧ (∀ x, D*(R x + min (u/T) 1 * S x) ≤ Z x) ∧
      Integrable (fun x => Z x ^ 32) μ ∧
      (∫ x, Z x ^ 32 ∂μ) ≤ ((2*D)^32*(M+W))*u^16 := by
  let c := min (u/T) 1
  have hc : 0 ≤ c := le_min (by positivity) zero_le_one
  let Z := fun x => 2*D*max (R x) (c*S x)
  have he (x) : Z x ^ 32 = (2*D)^32 * max (R x ^ 32) (c^32 * S x ^ 32) := by
    unfold Z
    rw [mul_pow, max_pow_of_nonneg (hr x) (mul_nonneg hc (hs x)), mul_pow c]
  have hj' : Integrable (fun x => c^32 * S x ^ 32) μ := hj.const_mul _
  have hmax : Integrable (fun x => max (R x ^ 32) (c^32 * S x ^ 32)) μ := hi.sup hj'
  refine ⟨Z,?_,?_,?_,?_⟩
  · intro x
    exact mul_nonneg (by positivity) ((hr x).trans (le_max_left _ _))
  · intro x
    unfold Z
    rw [mul_comm 2 D, mul_assoc D, two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _)) hd
  · simp_rw [he]
    exact hmax.const_mul _
  · simp_rw [he]
    rw [integral_const_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsum : Integrable (fun x => R x ^ 32 + c^32 * S x ^ 32) μ := hi.add hj'
    refine (integral_mono hmax hsum ?_).trans ?_
    · intro x
      exact max_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left (by positivity))
    · rw [integral_add hi hj', integral_const_mul, add_mul]
      apply add_le_add hm
      calc
        _ ≤ c^32 * (W * T^16) := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = W * (c^32 * T^16) := mul_left_comm _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (drift_scale ht hu) hw

end GreedyEmpirical

#print axioms GreedyEmpirical.drift_envelope
