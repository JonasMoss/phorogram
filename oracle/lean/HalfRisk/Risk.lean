module

public import HalfRisk.Upper

/-! # The sharp oracle risk on the half-line

`half_sharp_risk`: for every density in H¹[0,∞), n^{2/3} times the oracle risk tends to the constant
times ∫ (f |f'|)^{2/3} over [0,∞). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open GeneralPilot LineRisk SharpRisk
variable {f : ℝ → ℝ}

/-- The limit is positive. If f f' vanished almost everywhere, f² would be constant. -/
theorem halfLimit_pos (h : HalfH1 f) : 0 < halfLimit f := by
  rw [halfLimit_eq]
  refine mul_pos sharpC_pos ?_
  refine lt_of_le_of_ne (integral_nonneg (risk_nn h)) fun h0 => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (risk_nn h) (risk_int h)).mp h0.symm
  have h2 : ∀ᵐ x, 0 < x → f x * deriv f x = 0 := by
    filter_upwards [h1] with x hx hx0
    rw [Pi.zero_apply, risk_eq hx0] at hx
    have h3 := (Real.rpow_eq_zero (mul_nonneg (h.nonneg x hx0.le) (abs_nonneg _))
      (by norm_num)).mp hx
    rcases mul_eq_zero.mp h3 with h4 | h4
    · rw [h4, zero_mul]
    · rw [abs_eq_zero.mp h4, mul_zero]
  have hconst (x : ℝ) (hx : 0 ≤ x) : f x * f x = f 0 * f 0 := by
    have h3 := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub (h.ac x hx) (h.ac x hx)
    have h4 : (∫ y in (0:ℝ)..x, (deriv f y * f y + f y * deriv f y)) = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) (h2.mono fun y hy hy1 => by
        rw [uIoc_of_le hx] at hy1
        rw [mul_comm (deriv f y), hy hy1.1, add_zero]), intervalIntegral.integral_zero]
    linarith
  have h3 : IntegrableOn (fun _ : ℝ => f 0 * f 0) (Ici 0) :=
    h.sq.congr_fun (fun x hx => by simp only [pow_two]; exact hconst x hx) measurableSet_Ici
  have h4 : f 0 * f 0 = 0 := by
    rcases (integrableOn_const_iff eNorm_ne_top).mp h3 with h4 | h4
    · exact eNorm_eq_zero.mp h4
    · simp at h4
  have h6 := h.total
  rw [setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ici fun x hx =>
    mul_self_eq_zero.mp ((hconst x hx).trans h4)] at h6
  simp at h6

theorem fine_univ_half {d K w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) : HalfFine univ d K w :=
  ⟨mem_univ _, fun z _ _ => ⟨z, mem_univ _, by linarith, le_rfl⟩,
    fun z _ => ⟨z, mem_univ _, by linarith, le_rfl⟩⟩

/-- **The sharp oracle risk on the half-line**, for every density in H¹[0,∞). -/
theorem half_sharp_risk (h : HalfH1 f) :
    IntegrableOn (fun x => (f x * |deriv f x|)^(2/3:ℝ)) (Ici 0) ∧ 0 < halfLimit f ∧
    (∀ n : ℕ, Integrable (halfOracle f (n := n)) (sampleLaw n (halfLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, halfOracle f X ∂sampleLaw n (halfLaw f)) atTop
      (𝓝 (halfLimit f)) := by
  have hi := risk_int h
  rw [risk_indicator, integrable_indicator_iff measurableSet_Ioi,
    ← integrableOn_Ici_iff_integrableOn_Ioi] at hi
  rw [halfLaw_eq]
  refine ⟨hi, halfLimit_pos h, halfOracle_integrable h,
    tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · filter_upwards [half_lower h (half_pos (sub_pos.mpr ha))] with n h2
    linarith
  · have hδ : 0 < (a - halfLimit f)/2 := by linarith
    filter_upwards [half_upper h one_pos (d := fun _ => 0) (K := fun n => n) (fun _ => le_rfl)
      tendsto_natCast_atTop_atTop (by simp) hδ] with n ⟨U, hUi, hUe, hU⟩
    have h1 : ∫ X, halfOracle f X ∂sampleLaw n (tailLaw (cut f)) ≤
        ∫ X, U X ∂sampleLaw n (tailLaw (cut f)) :=
      integral_mono_ae (halfOracle_integrable h n) hUi (hU.mono fun X hX => by
        have h2 := hX univ (fine_univ_half le_rfl (by positivity))
        rwa [univ_inter, ← halfOracle_eq] at h2)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)
    linarith

end OracleCount.HalfRisk
