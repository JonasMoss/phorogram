module

public import Count.Process

/-! A one-sided excursion from four scalar moments. A polynomial minorant
combines the interpolation and second-moment estimates in a single integral. -/

open MeasureTheory ProbabilityTheory Filter Real Set OracleCount.Dyadic
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma excursion_poly (z m i : ℝ) (hi : 0 ≤ i)
    (h : 1/8 < max z 0 - m → i = 1) :
    12*z^2 - z^4 + 16*z - 32*m ≤ 4 + z^2 + m^2 + 512*i := by
  have hpoly : 12*z^2 - z^4 ≤ 16*|z| := by
    have h₀ := mul_nonneg (sq_nonneg (|z|-2)) (by positivity : 0 ≤ |z|^2 + 4*|z|)
    have h₁ : 12*|z|^2 - |z|^4 ≤ 16*|z| := by linarith only [h₀]
    simpa only [sq_abs, show |z|^4 = z^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]] using h₁
  have ha : |z| + z = 2 * max z 0 := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz, max_eq_left hz]; ring
    · rw [abs_of_nonpos hz, max_eq_right hz]; ring
  by_cases hs : 1/8 < max z 0 - m
  · have h₂ : (max z 0)^2 ≤ z^2 := by
      rcases le_total 0 z with hz | hz
      · rw [max_eq_left hz]
      · rw [max_eq_right hz]; simpa using sq_nonneg z
    linarith only [hpoly, ha, h hs, h₂, sq_nonneg (max z 0 - 16), sq_nonneg (m + 16)]
  · linarith only [hpoly, ha, le_of_not_gt hs, hi, sq_nonneg z, sq_nonneg m]

/-- The event may also enforce any prescribed almost-sure path property. -/
theorem excursion_event {Z M : Ω → ℝ} {A : Ω → Prop} (ha : ∀ᵐ w ∂P, A w)
    (hz : Integrable Z P) (hz₂ : Integrable (fun w => Z w ^ 2) P)
    (hz₄ : Integrable (fun w => Z w ^ 4) P) (ez : (∫ w, Z w ∂P) = 0)
    (ez₂ : (∫ w, Z w ^ 2 ∂P) = 1) (ez₄ : (∫ w, Z w ^ 4 ∂P) ≤ 4)
    (hm : Integrable M P) (hm₂ : Integrable (fun w => M w ^ 2) P)
    (em : (∫ w, M w ∂P) = 0) (em₂ : (∫ w, M w ^ 2 ∂P) ≤ 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1/256 ≤ P.real E ∧
      ∀ w ∈ E, A w ∧ 1/8 < max (Z w) 0 - M w := by
  let S := fun w => max (Z w) 0 - M w
  have hs : AEMeasurable S P := (hz.pos_part.sub hm).aemeasurable
  let E := {w | 1/8 < hs.mk S w} ∩ (toMeasurable P {w | ¬ (A w ∧ S w = hs.mk S w)})ᶜ
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const hs.measurable_mk).inter (measurableSet_toMeasurable _ _).compl
  have ht : ∀ᵐ w ∂P, w ∉ toMeasurable P {w | ¬ (A w ∧ S w = hs.mk S w)} := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq, measure_toMeasurable]
    exact ae_iff.mp (ha.and hs.ae_eq_mk)
  refine ⟨E,hE,?_,?_⟩
  · have h₄ := integrable_const (μ := P) (4:ℝ)
    have hi := (integrable_const (μ := P) (512:ℝ)).indicator hE
    have hle := integral_mono_ae ((((hz₂.const_mul 12).sub hz₄).add
      (hz.const_mul 16)).sub (hm.const_mul 32)) (((h₄.add hz₂).add hm₂).add hi) (by
        filter_upwards [ht, hs.ae_eq_mk] with w hw he
        simp only [Pi.add_apply, Pi.sub_apply]
        by_cases he' : w ∈ E
        · rw [indicator_of_mem he']
          simpa using excursion_poly (Z w) (M w) 1 zero_le_one (fun _ => rfl)
        · rw [indicator_of_notMem he']
          simpa using excursion_poly (Z w) (M w) 0 le_rfl
            (fun h => (he' ⟨show 1/8 < hs.mk S w from he ▸ (show 1/8 < S w from h), hw⟩).elim))
    rw [integral_sub' (((hz₂.const_mul 12).sub hz₄).add (hz.const_mul 16)) (hm.const_mul 32),
      integral_add' ((hz₂.const_mul 12).sub hz₄) (hz.const_mul 16),
      integral_sub' (hz₂.const_mul 12) hz₄, integral_add' ((h₄.add hz₂).add hm₂) hi,
      integral_add' (h₄.add hz₂) hm₂, integral_add' h₄ hz₂, integral_indicator_const _ hE] at hle
    simp only [integral_const_mul, ez₂, ez, em, integral_const, probReal_univ,
      smul_eq_mul] at hle
    linarith
  · rintro w ⟨hw,hb⟩
    have h' : A w ∧ S w = hs.mk S w :=
      not_not.mp fun hn => hb (subset_toMeasurable P _ (show w ∈ {w | ¬ (A w ∧ S w = hs.mk S w)} from hn))
    exact ⟨h'.1, show 1/8 < S w by rw [h'.2]; exact hw⟩

end OracleCount
