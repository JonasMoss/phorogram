module
public import Penalised.FastSlopeSumNoise
import Mathlib.Tactic

/-! Integrate the two exceptional costs in the all-long comparison.
See oracle/notes/response-profile.md, Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumLongTail
open MeasureTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n k : ℕ} {t L C T R U : ℝ} {E F : Set Ω} {J X : Ω → ℝ}

private theorem combine (hL : 1 ≤ L) (hn : L ≤ (n:ℝ)) (ht : 0 < t)
    (hC : 0 < C) (hT : 0 < T) (hR : 0 < R) (hU : 0 < U) :
    L*(t*U*L^20*(T/L^80+(C+T)/L^30) + t*20*(n:ℝ)^(k+4)*(R/(n:ℝ)^(k+10))) ≤
      t*((U*(C+2*T)+20*R)/L) := by
  have hl := zero_lt_one.trans_le hL
  have hn' := hl.trans_le hn
  have h₁ : T/L^80 ≤ T/L^22 := div_le_div_of_nonneg_left hT.le
    (by positivity) (pow_le_pow_right₀ hL (by decide : 22 ≤ 80))
  have h₂ : (C+T)/L^30 ≤ (C+T)/L^22 := div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_right₀ hL (by decide : 22 ≤ 30))
  have h₃ : R/(n:ℝ)^(k+10) ≤ R/((n:ℝ)^(k+4)*L^2) := by
    apply div_le_div_of_nonneg_left hR.le (by positivity)
    rw [show k+10 = k+4+6 by omega,pow_add (n:ℝ) (k+4) 6]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hL (by decide : 2 ≤ 6)).trans
      (pow_le_pow_left₀ hl.le hn 6)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ t*U*L^20))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ t*20*(n:ℝ)^(k+4)))) hl.le).trans_eq ?_
  field_simp
  ring

/-- The squared-score envelope controls the first exception. The
second exception uses a deterministic bound in powers of n.
The two exceptional sets may overlap. -/
theorem integrate (hL : 1 ≤ L) (hn : L ≤ (n:ℝ)) (ht : 0 < t)
    (hC : 0 < C) (hT : 0 < T) (hR : 0 < R) (hU : 0 < U)
    (hJ : Integrable J μ) (hJ₀ : ∀ Y, 0 ≤ J Y)
    (hJ₂ : Integrable (fun Y => J Y ^ 2) μ)
    (hmean : (∫ Y, J Y ^ 2 ∂μ) ≤ C*L^20) (hX : Integrable X μ)
    (hE : MeasurableSet E) (he : μ.real E ≤ T/L^80)
    (hF : MeasurableSet F) (hf : μ.real F ≤ R/(n:ℝ)^(k+10))
    (hg : ∀ᵐ Y ∂μ, Y ∉ E ∪ F → X Y ≤ 0)
    (hm : ∀ᵐ Y ∂μ, Y ∉ F → X Y ≤ t*U*L^20*(1+J Y))
    (ha : ∀ᵐ Y ∂μ, X Y ≤ t*20*(n:ℝ)^(k+4)) :
    L*(∫ Y, X Y ∂μ) ≤ t*((U*(C+2*T)+20*R)/L) := by
  have hl := zero_lt_one.trans_le hL
  have h₁ : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hE
  have h₂ := hJ.indicator hE
  have h₃ : Integrable (F.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hF
  have hA := (h₁.add h₂).const_mul (t*U*L^20)
  have hB := h₃.const_mul (t*20*(n:ℝ)^(k+4))
  have hi := integral_mono_ae hX (hA.add hB) (by
    filter_upwards [hg,hm,ha] with Y hgood hmid hall
    simp only [Pi.add_apply]
    by_cases hy : Y ∈ F
    · rw [indicator_of_mem hy,Pi.one_apply,mul_one]
      exact hall.trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
        (add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (indicator_nonneg (fun Z _ => hJ₀ Z) _))))
    rw [indicator_of_notMem hy,mul_zero,add_zero]
    by_cases hx : Y ∈ E
    · rw [indicator_of_mem hx,indicator_of_mem hx,Pi.one_apply]
      exact hmid hy
    rw [indicator_of_notMem hx,indicator_of_notMem hx,add_zero,mul_zero]
    exact hgood (not_or.mpr ⟨hx,hy⟩))
  simp only [Pi.add_apply] at hA hi
  rw [integral_add hA hB,integral_const_mul,integral_const_mul,integral_add h₁ h₂,
    integral_indicator_one hE,integral_indicator_one hF] at hi
  have hj := SlopeSumNoise.rare 30 hl hJ hJ₂ hmean hE he
  refine (mul_le_mul_of_nonneg_left (hi.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add he hj) (by positivity))
    (mul_le_mul_of_nonneg_left hf (by positivity)))) hl.le).trans ?_
  exact combine hL hn ht hC hT hR hU

end OracleCount.Penalised.Extreme.Fast.SlopeSumLongTail
