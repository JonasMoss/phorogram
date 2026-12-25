module

public import TameBins.ExampleCriteria
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A density with infinitely many wiggles is not in the class
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f : ℝ → ℝ}

/-- If arbitrarily far to the right `f'` is positive and later negative, then `f` has infinitely
many pieces. -/
theorem not_shape_of_turns
    (h : ∀ b, ∃ x y, b < x ∧ x < y ∧ 0 < deriv f x ∧ deriv f y < 0) : ¬Shape f := by
  intro hf
  obtain ⟨Z, hZ⟩ := hf.pieces
  obtain ⟨b, hb⟩ := Z.bddAbove
  obtain ⟨x, y, h1, h2, h3, h4⟩ := h b
  have hx : x ∈ Ioo b (y + 1) := ⟨h1, by linarith⟩
  have hy : y ∈ Ioo b (y + 1) := ⟨h1.trans h2, by linarith⟩
  have flat : ∀ c, ¬∀ x ∈ Ioo b (y + 1), f x = c := fun c hc => by
    have h5 : f =ᶠ[𝓝 x] fun _ => c := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu using hc u hu
    rw [h5.deriv_eq, deriv_const] at h3
    exact lt_irrefl _ h3
  rcases hZ b (y + 1) (h1.trans (by linarith)) (fun z hz hz' => (hb hz).not_gt hz'.1)
    with h0 | ⟨c, _, hc⟩ | hc
  · exact flat 0 h0
  · exact flat c hc
  · have hsub : Icc x y ⊆ Ioo b (y + 1) := fun u hu =>
      ⟨h1.trans_le hu.1, hu.2.trans_lt (by linarith)⟩
    have hcont : ContinuousOn (deriv f) (Icc x y) :=
      (hc.smooth.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).mono hsub
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' h2.le hcont ⟨h4.le, h3.le⟩
    exact hc.slope u (hsub hu) hu'

/-- The density `(2 + sin x) / (2π (1 + x²))`. -/
def wiggle : ℝ → ℝ := fun x => (2 + Real.sin x) / (2 * Real.pi * (1 + x ^ 2))

theorem wiggle_eq (x : ℝ) : wiggle x =
    (2 * Real.pi)⁻¹ * (2 * (1 + x ^ 2)⁻¹ + Real.sin x * (1 + x ^ 2)⁻¹) := by
  have : 0 < 1 + x ^ 2 := by positivity
  have := Real.pi_pos
  unfold wiggle
  field_simp

theorem wiggle_density : Density wiggle := by
  have hm : Measurable wiggle := by unfold wiggle; fun_prop
  have i1 : Integrable fun x : ℝ => 2 * (1 + x ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul 2
  have i2 : Integrable fun x : ℝ => Real.sin x * (1 + x ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun x => by simpa using Real.abs_sin_le_one x)
  have e : wiggle = fun x => (2 * Real.pi)⁻¹ * (2 * (1 + x ^ 2)⁻¹ + Real.sin x * (1 + x ^ 2)⁻¹) :=
    funext wiggle_eq
  have odd : ∫ x : ℝ, Real.sin x * (1 + x ^ 2)⁻¹ = 0 := by
    have h := integral_neg_eq_self (fun x : ℝ => Real.sin x * (1 + x ^ 2)⁻¹) volume
    simp only [Real.sin_neg, neg_sq, neg_mul, integral_neg] at h
    linarith
  refine ⟨hm, fun x => ?_, ?_, ?_⟩
  · have := Real.neg_one_le_sin x
    have := Real.pi_pos
    exact div_nonneg (by linarith) (by positivity)
  · rw [e]; exact (i1.add i2).const_mul _
  · rw [e, integral_const_mul, integral_add i1 i2, odd, integral_const_mul,
      integral_univ_inv_one_add_sq]
    have := Real.pi_pos
    field_simp
    norm_num

theorem wiggle_deriv (x : ℝ) : deriv wiggle x =
    (Real.cos x * (1 + x ^ 2) - (2 + Real.sin x) * (2 * x)) / (2 * Real.pi * (1 + x ^ 2) ^ 2) := by
  have h0 : 0 < 1 + x ^ 2 := by positivity
  have := Real.pi_pos
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (1 + x ^ 2)) (2 * Real.pi * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1).const_mul (2 * Real.pi)
  have h2 := ((Real.hasDerivAt_sin x).const_add 2).div h1 (by positivity)
  refine h2.deriv.trans ?_
  field_simp

/-- **Example 8.** A smooth, positive density with infinitely many wiggles is not in the class. -/
theorem wiggle_not_shape : ¬Shape wiggle := by
  refine not_shape_of_turns fun b => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (max b 4 / (2 * Real.pi))
  have hpi := Real.pi_pos
  rw [div_lt_iff₀ (by positivity)] at hk
  have hb := (le_max_left b 4).trans_lt hk
  have h4 := (le_max_right b 4).trans_lt hk
  refine ⟨k * (2 * Real.pi), k * (2 * Real.pi) + Real.pi, hb, by linarith, ?_, ?_⟩
  · rw [wiggle_deriv, Real.cos_nat_mul_two_pi, show Real.sin (k * (2 * Real.pi)) = 0 by
      simpa using Real.sin_add_nat_mul_two_pi 0 k]
    exact div_pos (by nlinarith) (by positivity)
  · rw [wiggle_deriv, Real.cos_nat_mul_two_pi_add_pi, Real.sin_add_pi,
      show Real.sin (k * (2 * Real.pi)) = 0 by simpa using Real.sin_add_nat_mul_two_pi 0 k]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

end TameBins
