module
public import GridCounts.LLNCenter
import GridCounts.GaussMean
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Removing the clip under two second moment bounds

For oracle/notes/ratio-one-general.md, §5, Step 4.
Outside an exceptional event we use a second moment for the observed
statistic and a second moment under the independent path law at the
observed score. On the exceptional event we pay the deterministic bound.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {K M B δ : ℝ} {E : Set Ω} {F : α × ℝ → ℝ} {Z : Ω → α} {S : Ω → ℝ}

private theorem bounded_sq_integrable {X : Ω → ℝ} (hm : Measurable X)
    (hn : ∀ ω, 0 ≤ X ω) (hb : ∀ ω, X ω ≤ M) :
    Integrable (fun ω => X ω ^ 2) P := by
  refine (integrable_const (M ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  exact .of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hn ω) (hb ω) _

private theorem good_event_mean {X H : Ω → ℝ} {c R : ℝ} (hB : 0 ≤ B)
    (hE : MeasurableSet E) (he : P.real E ≤ δ) (hi : Integrable X P)
    (hp : (∫ ω in Eᶜ, X ω ∂P) ≤ B) (hm : Measurable H) (hn : ∀ ω, 0 ≤ H ω)
    (hb : ∀ ω, H ω ≤ R) (hc : 0 ≤ c) (hg : ∀ ω ∉ E, H ω ≤ c * (X ω + B)) :
    (∫ ω, H ω ∂P) ≤ c * (2*B) + R*δ := by
  have hj : Integrable H P := (integrable_const R).mono' hm.aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hn ω)]; exact hb ω)
  rw [← integral_add_compl hE hj,add_comm]
  apply add_le_add
  · refine (setIntegral_mono_on hj.integrableOn
      (((hi.add (integrable_const B)).const_mul c).integrableOn) hE.compl hg).trans ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hi.integrableOn (integrable_const _),
      setIntegral_const,smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [two_mul]
    exact add_le_add hp (mul_le_of_le_one_left hB measureReal_le_one)
  · obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    refine (integral_mono hj.integrableOn (integrable_const R) hb).trans ?_
    rw [setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left he ((hn ω).trans (hb ω))

private theorem score_clip_sq (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hb : ∀ z, F z ≤ M) (hK : 0 < K) {s : ℝ}
    (hq : (∫ v, F (v,s) ^ 2 ∂Q) ≤ B) :
    (∫ v, min (F (v,s)) K ∂Q) ^ 2 ≤ B := by
  have hm' : Measurable (fun v => F (v,s)) := hm.comp (measurable_id.prodMk measurable_const)
  have hn' (v) := le_min (hn (v,s)) hK.le
  have hi := bounded_sq_integrable (P := Q) (hm'.min measurable_const) hn'
    (fun v => min_le_right _ _)
  have hj := bounded_sq_integrable (P := Q) hm' (fun v => hn _) (fun v => hb _)
  have hv := variance_nonneg (fun v => min (F (v,s)) K) Q
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq
    (hm'.min measurable_const).aestronglyMeasurable).mpr hi)] at hv
  refine (sub_nonneg.mp hv).trans ((integral_mono hi hj ?_).trans hq)
  exact fun v => pow_le_pow_left₀ (hn' v) (min_le_left _ _) _

private theorem score_clip_error (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hb : ∀ z, F z ≤ M) (hK : 0 < K) (z : α × ℝ)
    (hq : (∫ v, F (v,z.2) ^ 2 ∂Q) ≤ B) :
    |centered Q F z - centered Q (fun u => min (F u) K) z| ≤
      (1/K) * (F z ^ 2 + B) := by
  have hm' : Measurable (fun v => F (v,z.2)) := hm.comp (measurable_id.prodMk measurable_const)
  have hi := bounded_sq_integrable (P := Q) hm' (fun v => hn _) (fun v => hb _)
  obtain ⟨h₀,h₁⟩ := mean_tail hm' hi hq hK
  have h₂ : F z - min (F z) K ≤ F z ^ 2 / K := by
    rcases le_total (F z) K with h|h
    · rw [min_eq_left h,sub_self]
      positivity
    rw [min_eq_right h,le_div_iff₀ hK]
    nlinarith [sq_nonneg (F z - K)]
  unfold centered
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)),abs_of_nonneg h₀]
  exact (add_le_add h₂ h₁).trans_eq (by ring)

theorem centered_clip_bounds (hZ : Measurable Z) (hS : Measurable S)
    (hm : Measurable F) (hn : ∀ z, 0 ≤ F z) (hb : ∀ z, F z ≤ M)
    (hK : 0 < K) (hB : 0 ≤ B) (hE : MeasurableSet E) (he : P.real E ≤ δ)
    (hp : (∫ ω in Eᶜ, F (Z ω,S ω) ^ 2 ∂P) ≤ B)
    (hq : ∀ ω ∉ E, (∫ v, F (v,S ω) ^ 2 ∂Q) ≤ B) :
    (∫ ω, centered Q (fun z => min (F z) K) (Z ω,S ω) ^ 2 ∂P) ≤ 4*B + K^2*δ ∧
    (∫ ω, |centered Q F (Z ω,S ω) -
      centered Q (fun z => min (F z) K) (Z ω,S ω)| ∂P) ≤ 2*B/K + 2*M*δ := by
  let Y := fun ω => (Z ω,S ω)
  let G := fun z => min (F z) K
  have hY : Measurable Y := hZ.prodMk hS
  have hG : Measurable G := hm.min measurable_const
  have hnG (z) : 0 ≤ G z := le_min (hn z) hK.le
  have hbG (z) : G z ≤ K := min_le_right _ _
  have hW := (measurable_centered Q hG).comp hY
  have hi := bounded_sq_integrable (P := P) (hm.comp hY) (fun ω => hn _) (fun ω => hb _)
  constructor
  · refine (good_event_mean (c := 2) (R := K^2) hB hE he hi hp (hW.pow_const 2)
      (fun ω => sq_nonneg _) ?_ (by norm_num) ?_).trans_eq (by ring)
    · intro ω
      exact sq_le_sq.mpr ((abs_centered_le Q hG hnG hbG _).trans (le_abs_self _))
    intro ω hω
    have hu : G (Y ω) ^ 2 ≤ F (Y ω) ^ 2 :=
      pow_le_pow_left₀ (hnG _) (min_le_left _ _) _
    have hv : (∫ v, G (v,S ω) ∂Q) ^ 2 ≤ B := score_clip_sq hm hn hb hK (hq ω hω)
    change (G (Y ω) - ∫ v, G (v,S ω) ∂Q)^2 ≤ 2 * (F (Y ω)^2 + B)
    nlinarith only [hu,hv,sq_nonneg (G (Y ω) + ∫ v, G (v,S ω) ∂Q)]
  · have hU := (measurable_centered Q hm).comp hY
    refine (good_event_mean (c := 1/K) (R := 2*M) hB hE he hi hp
      (continuous_abs.measurable.comp (hU.sub hW))
      (fun ω => abs_nonneg _) ?_ (by positivity) ?_).trans_eq (by ring)
    · intro ω
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (abs_centered_le Q hm hn hb _)
        (abs_centered_le Q hG hnG (fun z => (min_le_left _ _).trans (hb z)) _))
    exact fun ω hω => score_clip_error hm hn hb hK (Y ω) (hq ω hω)

end OracleCount.GridCone
