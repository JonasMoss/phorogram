module
public import GridCounts.TieClip
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Mean count discrepancy after clipping

For oracle/notes/ratio-one-general.md, §5, Step 3a(e).
The coarse failure costs the worst case M. On the remaining samples,
the count budget K permits a cutoff 6A. This same cutoff pays for
the coupling disagreement and for the second approximation failure.
-/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {L : Measure (α × α)} {Y : Ω → α} {τ : α → ℝ} {δ U A M η ρ B H : ℝ}
    {K V diff : Ω → ℝ} {E E' : Set Ω}

theorem tie_clip_mean (hY : Measurable Y)
    (h₁ : L.map Prod.fst = P.map Y) (h₂ : L.map Prod.snd = Q)
    (hδ : L.real {z | z.1 ≠ z.2} ≤ δ)
    (ht : Measurable τ) (ht₀ : ∀ x, 0 ≤ τ x) (hti : Integrable τ Q)
    (hU : (∫ x, τ x ∂Q) ≤ U) (hA : 0 < A) (hM : 0 ≤ M)
    (_hK : Measurable K) (hk : ∀ ω, 0 ≤ K ω)
    (hK2 : Integrable (fun ω => K ω ^ 2) P) (hB : (∫ ω, K ω ^ 2 ∂P) ≤ B)
    (hV : Measurable V) (hv : ∀ ω, 0 ≤ V ω)
    (hV2 : Integrable (fun ω => V ω ^ 2) P) (hH : (∫ ω, V ω ^ 2 ∂P) ≤ H)
    (hE : MeasurableSet E) (hη : P.real E ≤ η)
    (hE' : MeasurableSet E') (hρ : P.real E' ≤ ρ)
    (hd : Measurable diff) (hd₀ : ∀ ω, 0 ≤ diff ω)
    (hb : ∀ᵐ ω ∂P, diff ω ≤ M ∧ (ω ∉ E → diff ω ≤ 6*K ω ∧
      (ω ∉ E' → K ω ≤ A → diff ω ≤ τ (Y ω) + 4*V ω))) :
    Integrable diff P ∧
      (∫ ω, diff ω ∂P) ≤ M*η + 6*B/A + U + 6*A*δ + 4*√H + 6*A*ρ := by
  have hdi : Integrable diff P := by
    refine (integrable_const M).mono' hd.aestronglyMeasurable ?_
    filter_upwards [hb] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (hd₀ _)]
    exact h.1
  have hV' := (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).mpr hV2
  have hVmean : (∫ ω, V ω ∂P) ≤ √H := by
    have hvar := variance_nonneg V P
    rw [variance_eq_sub hV'] at hvar
    exact le_sqrt_of_sq_le ((sub_nonneg.mp hvar).trans hH)
  have hc : 0 ≤ 6*A := by positivity
  obtain ⟨i₃,hclip⟩ := tie_clip_transfer hY h₁ h₂ hδ ht ht₀ hti hU hc
  have i₁ : Integrable (E.indicator (fun _ => M)) P := (integrable_const M).indicator hE
  have i₂ := hK2.const_mul (6/A)
  have i₄ := (hV'.integrable (by norm_num)).const_mul 4
  have i₅ : Integrable (E'.indicator (fun _ => 6*A)) P := (integrable_const _).indicator hE'
  refine ⟨hdi,(integral_mono_ae hdi ((((i₁.add i₂).add i₃).add i₄).add i₅) ?_).trans ?_⟩
  · filter_upwards [hb] with ω h
    simp only [Pi.add_apply]
    have h₂' : 0 ≤ 6/A * K ω ^ 2 := by positivity
    have h₃ : 0 ≤ min (6*A) (τ (Y ω)) := le_min hc (ht₀ _)
    have h₄ : 0 ≤ 4*V ω := mul_nonneg (by norm_num) (hv ω)
    have h₅ : 0 ≤ E'.indicator (fun _ => 6*A) ω := indicator_nonneg (fun _ _ => hc) _
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      linarith only [h.1,h₂',h₃,h₄,h₅]
    rw [indicator_of_notMem hw]
    obtain ⟨hcount,hgood⟩ := h.2 hw
    rcases le_or_gt (K ω) A with hlo|hhi
    · have hcut : diff ω ≤ 6*A := hcount.trans (by gcongr)
      by_cases hw' : ω ∈ E'
      · rw [indicator_of_mem hw']
        linarith only [hcut,h₂',h₃,h₄]
      have hmin : diff ω - 4*V ω ≤ min (6*A) (τ (Y ω)) :=
        le_min (by linarith only [hcut,h₄]) (sub_le_iff_le_add.mpr (hgood hw' hlo))
      linarith only [hmin,h₂',h₅]
    · have htail : 6*K ω ≤ 6/A * K ω ^ 2 := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hA]
        linarith only [mul_le_mul_of_nonneg_left hhi.le (hk ω)]
      linarith only [hcount,htail,h₃,h₄,h₅]
  · rw [integral_add' (((i₁.add i₂).add i₃).add i₄) i₅, integral_add' ((i₁.add i₂).add i₃) i₄,
      integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂, integral_indicator_const _ hE,
      integral_indicator_const _ hE', smul_eq_mul, smul_eq_mul,
      integral_const_mul, integral_const_mul]
    have htail := mul_le_mul_of_nonneg_left hB (show 0 ≤ 6/A by positivity)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at htail
    rw [div_mul_eq_mul_div]
    linarith only [htail,hclip,hVmean,mul_le_mul_of_nonneg_left hη hM,
      mul_le_mul_of_nonneg_left hρ hc]

end OracleCount.GridCone
