module
public import Penalised.FastScanCover
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import Mathlib.Tactic

/-! The law of a Brownian strip supremum and its normalised exponential moment. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanReflection
open Real MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem adapted_max (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) (T : ℝ≥0) :
    Measurable[ℱ T] (processRunningMax W T) := by
  refine measurable_of_Ici fun a => ?_
  rw [show processRunningMax W T ⁻¹' Ici a = {ω | levelPassageTime W a ω ≤ T} by
    ext ω
    exact (levelPassageTime_le_iff_le_processRunningMax (hc ω) T a).symm]
  exact isStoppingTime_levelPassageTime hW.adapted hc a T

theorem reflection (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T : ℝ≥0} (ht : 0 < T) :
    IdentDistrib (processRunningMax W T) (fun ω => |W T ω|) P P := by
  have hm := (adapted_max hW hc T).mono (ℱ.le T) le_rfl
  have he : Measurable (fun ω => |W T ω|) := continuous_abs.measurable.comp
    ((hW.adapted T).mono (ℱ.le T) le_rfl)
  refine ⟨hm.aemeasurable, he.aemeasurable, Measure.ext_of_Ici _ _ fun a => ?_⟩
  rw [Measure.map_apply hm measurableSet_Ici, Measure.map_apply he measurableSet_Ici]
  rcases le_total 0 a with ha|ha
  · exact hW.measure_le_processRunningMax_eq_abs hc h0 ht ha
  have h1 : processRunningMax W T ⁻¹' Ici a = univ := by
    refine eq_univ_of_forall fun ω => ha.trans ?_
    rw [← h0 ω]
    exact le_processRunningMax_of_mem_Icc (hc ω) ⟨le_rfl, T.val_nonneg⟩
  have h2 : (fun ω => |W T ω|) ⁻¹' Ici a = univ :=
    eq_univ_of_forall fun ω => ha.trans (abs_nonneg _)
  rw [h1,h2]

omit [IsProbabilityMeasure P] in
theorem normalized_law (hW : IsFilteredPreBrownianReal ℱ W P)
    {T : ℝ≥0} (ht : 0 < T) :
    HasLaw (fun ω => W T ω / √(T:ℝ)) (gaussianReal 0 1) P := by
  have h := gaussianReal_div_const (hW.hasLaw_eval T) (√(T:ℝ))
  have hv : (NNReal.mk ((√(T:ℝ))^2) (sq_nonneg _)) = T :=
    NNReal.eq (sq_sqrt T.val_nonneg)
  rwa [zero_div, hv, div_self ht.ne'] at h

theorem max_moment (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T : ℝ≥0} (ht : 0 < T) (a : ℝ) :
    Integrable (fun ω => exp (a * (processRunningMax W T ω / √(T:ℝ)))) P ∧
      (∫ ω, exp (a * (processRunningMax W T ω / √(T:ℝ))) ∂P) ≤ 2 * exp (a^2/2) := by
  refine ScanCover.reflected_moment (normalized_law hW ht) a ?_
  have h := (reflection hW hc h0 ht).comp
    (show Measurable (fun x : ℝ => a * (x / √(T:ℝ))) by fun_prop)
  simpa only [Function.comp_def, abs_div, abs_of_nonneg (sqrt_nonneg (T:ℝ))] using h

omit [IsProbabilityMeasure P] in
theorem filtered_neg (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredPreBrownianReal ℱ (-W) P where
  toIsPreBrownianReal := hW.toIsPreBrownianReal.neg
  adapted t := (hW.adapted t).neg
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    rw [show (-W) t - (-W) s = (fun x : ℝ => -x) ∘ (W t - W s) by ext; simp; ring,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_neg.comap_le

/-- The range covers increments facing either direction. This avoids
time reversal at the left edge of the core. -/
def strip (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (a : ℝ) (ω : Ω) :=
  a * ((processRunningMax W T ω + processRunningMax (-W) T ω) / √(T:ℝ))

omit [IsProbabilityMeasure P] in
theorem adapted_strip (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) (T : ℝ≥0) (a : ℝ) :
    Measurable[ℱ T] (strip W T a) := by
  have hm := adapted_max hW hc T
  have hn := adapted_max (filtered_neg hW) (fun ω => (hc ω).neg) T
  exact measurable_const.mul ((hm.add hn).div_const _)

theorem strip_moment (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T : ℝ≥0} (ht : 0 < T) (a : ℝ) :
    Integrable (fun ω => exp (strip W T a ω)) P ∧
      (∫ ω, exp (strip W T a ω) ∂P) ≤ 4 * exp ((2*a)^2/2) := by
  obtain ⟨hi,hi'⟩ := max_moment hW hc h0 ht (2*a)
  obtain ⟨hj,hj'⟩ := max_moment (filtered_neg hW) (fun ω => (hc ω).neg)
    (fun ω => by simp [h0]) ht (2*a)
  have hb (ω : Ω) : exp (strip W T a ω) ≤
      exp (2*a * (processRunningMax W T ω / √(T:ℝ))) +
      exp (2*a * (processRunningMax (-W) T ω / √(T:ℝ))) := by
    unfold strip
    rw [add_div, mul_add]
    rcases le_total (a * (processRunningMax W T ω / √(T:ℝ)))
        (a * (processRunningMax (-W) T ω / √(T:ℝ))) with h|h
    · exact (exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_left (exp_pos _).le)
    exact (exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right (exp_pos _).le)
  have hm := (adapted_strip hW hc T a).mono (ℱ.le T) le_rfl
  have h : Integrable (fun ω => exp (strip W T a ω)) P :=
    (hi.add hj).mono_nonneg (measurable_exp.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le) (Filter.Eventually.of_forall hb)
  refine ⟨h, (integral_mono h (hi.add hj) hb).trans ?_⟩
  simp only [Pi.add_apply, integral_add hi hj]
  linarith

theorem strip_controls (hc : ∀ ω, Continuous (W · ω))
    {x y T : ℝ≥0} (hx : x ≤ T) (hy : y ≤ T) (ω : Ω) :
    W y ω - W x ω ≤ processRunningMax W T ω + processRunningMax (-W) T ω := by
  rw [sub_eq_add_neg]
  exact add_le_add (le_processRunningMax_of_mem_Icc (hc ω) ⟨bot_le,hy⟩)
    (le_processRunningMax_of_mem_Icc (X := -W) (ω := ω) (hc ω).neg ⟨bot_le,hx⟩)

omit [IsProbabilityMeasure P] in
theorem left_indep (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) (a r : ℝ) :
    IndepFun (strip W s a) (fun ω => (W t ω - W s ω) / r) P := by
  have h : IndepFun (W t - W s) (strip W s a) P :=
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right (hW.indep_sub hst)
      (adapted_strip hW hc s a).comap_le)
  exact h.symm.comp measurable_id (measurable_id.div_const r)

omit [IsProbabilityMeasure P] in
theorem right_indep (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) {s t : ℝ≥0} (hst : s ≤ t) (T : ℝ≥0) (a r : ℝ) :
    IndepFun (strip (fun u ω => W (t + u) ω - W t ω) T a)
      (fun ω => (W t ω - W s ω) / r) P := by
  let X := fun u ω => W (t + u) ω - W t ω
  have hm : ∀ u, StronglyMeasurable (X u) := fun u =>
    (((hW.adapted (t+u)).mono (ℱ.le _) le_rfl).sub
      ((hW.adapted t).mono (ℱ.le _) le_rfl)).stronglyMeasurable
  have hf := (hW.shift t).toIsPreBrownianReal.isFilteredPreBrownianReal_natural hm
  have hc' : ∀ ω, Continuous (X · ω) := fun ω =>
    ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have had : Measurable[Filtration.natural X hm T] (strip X T a) := adapted_strip hf hc' T a
  rw [Filtration.natural_eq_comap] at had
  have hi := hW.toIsPreBrownianReal.indepFun_shift t
  have hd := hi.comp (show Measurable (fun f : ℝ≥0 → ℝ => fun u : Iic T => f u)
      by fun_prop)
    (show Measurable (fun f : Iic t → ℝ => (f ⟨t,le_rfl⟩ - f ⟨s,hst⟩) / r)
      by fun_prop)
  exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left
    ((IndepFun_iff_Indep _ _ _).mp hd) had.comap_le)

end OracleCount.Penalised.Extreme.Fast.ScanReflection
