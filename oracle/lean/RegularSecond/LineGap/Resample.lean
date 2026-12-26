module

public import RegularSecond.LineGap.Bar

/-! # Drawing the observations in a unit interval again

If Z has the law of the sample and Y the law of n draws from the conditional density on (j,j+1],
independent of Z, then replacing each Z_i in the interval by j + Y_i does not change the law. So one
may fix Z and use only the randomness of Y. This takes the place of conditioning. -/

open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {f : ℝ → ℝ} {j : ℤ} {n : ℕ}

/-- The law of one observation. -/
def law1 (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x)

/-- One observation, drawn again if it is in the interval. -/
def redraw (j : ℤ) (p : ℝ × ℝ) : ℝ := if p.1 ∈ Ioc (j:ℝ) (j + 1) then j + p.2 else p.1

theorem measurable_redraw (j : ℤ) : Measurable (redraw j) :=
  Measurable.ite (measurable_fst measurableSet_Ioc) (measurable_snd.const_add _) measurable_fst

theorem law_bar (hf : WeakDensity f) (hp : 0 < pj f j) {s : Set ℝ} (hs : MeasurableSet s) :
    law1 f (Ioc (j:ℝ) (j + 1)) * law1 (bar f j (pj f j)) ((fun x => (j:ℝ) + x) ⁻¹' s) =
      law1 f (Ioc (j:ℝ) (j + 1) ∩ s) := by
  have hm : Measurable fun x : ℝ => (j:ℝ) + x := measurable_const_add _
  have h1 : law1 f (Ioc (j:ℝ) (j + 1)) = ENNReal.ofReal (pj f j) := by
    rw [law1, withDensity_apply _ measurableSet_Ioc, pj,
      ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (.of_forall hf.nonneg)]
  have h2 : law1 (bar f j (pj f j)) ((fun x => (j:ℝ) + x) ⁻¹' s) =
      ∫⁻ x, (Ioc (0:ℝ) 1 ∩ (fun x => (j:ℝ) + x) ⁻¹' s).indicator
        (fun x => ENNReal.ofReal (f (j + x) / pj f j)) x := by
    rw [law1, withDensity_apply _ (hm hs), ← lintegral_indicator (hm hs)]
    refine lintegral_congr_ae ?_
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h0] with x hx
    by_cases h : x ∈ (fun x => (j:ℝ) + x) ⁻¹' s
    · by_cases h3 : x ∈ Ioc (0:ℝ) 1
      · rw [indicator_of_mem h, indicator_of_mem (show x ∈ _ ∩ _ from ⟨h3, h⟩), bar, ite_eq_left (Ioc_subset_Icc_self h3)]
      · rw [indicator_of_mem h, indicator_of_notMem (show x ∉ Ioc (0:ℝ) 1 ∩ _ from fun h4 => h3 h4.1), bar,
          ite_eq_right fun h4 => h3 ⟨lt_of_le_of_ne h4.1 hx.symm, h4.2⟩, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ Ioc (0:ℝ) 1 ∩ _ from fun h4 => h h4.2)]
  have h3 : ∫⁻ x, (Ioc (0:ℝ) 1 ∩ (fun x => (j:ℝ) + x) ⁻¹' s).indicator
        (fun x => ENNReal.ofReal (f (j + x) / pj f j)) x =
      ∫⁻ x, (Ioc (j:ℝ) (j + 1) ∩ s).indicator (fun x => ENNReal.ofReal (f x / pj f j)) x := by
    rw [← lintegral_add_left_eq_self (fun x => (Ioc (j:ℝ) (j + 1) ∩ s).indicator _ x) (j:ℝ)]
    refine lintegral_congr fun x => ?_
    have : (x ∈ Ioc (0:ℝ) 1 ∩ (fun x => (j:ℝ) + x) ⁻¹' s) ↔ (j:ℝ) + x ∈ Ioc (j:ℝ) (j + 1) ∩ s := by
      simp only [mem_inter_iff, mem_Ioc, mem_preimage]
      constructor <;> rintro ⟨⟨a, b⟩, c⟩ <;> exact ⟨⟨by linarith, by linarith⟩, c⟩
    by_cases h : x ∈ Ioc (0:ℝ) 1 ∩ (fun x => (j:ℝ) + x) ⁻¹' s
    · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.2 h')]
  have hI := measurableSet_Ioc.inter hs (s₁ := Ioc (j:ℝ) (j + 1))
  rw [h2, h3, h1, lintegral_indicator hI, law1, withDensity_apply _ hI,
    ← lintegral_const_mul _ (hf.measurable.div_const _).ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']

theorem redraw_law (hf : WeakDensity f) (hp : 0 < pj f j)
    [IsProbabilityMeasure (law1 (bar f j (pj f j)))] :
    MeasurePreserving (redraw j) ((law1 f).prod (law1 (bar f j (pj f j)))) (law1 f) := by
  have : IsProbabilityMeasure (law1 f) := hf.isProbability
  refine ⟨measurable_redraw j, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_redraw j) hs]
  have h1 : redraw j ⁻¹' s = Ioc (j:ℝ) (j + 1) ×ˢ ((fun x => (j:ℝ) + x) ⁻¹' s) ∪
      ((Ioc (j:ℝ) (j + 1))ᶜ ∩ s) ×ˢ univ := by
    ext ⟨z, y⟩
    by_cases h : z ∈ Ioc (j:ℝ) (j + 1)
    · simp [redraw, h, -mem_Ioc]
    · simp [redraw, h, -mem_Ioc]
  have hd : Disjoint (Ioc (j:ℝ) (j + 1) ×ˢ ((fun x => (j:ℝ) + x) ⁻¹' s))
      (((Ioc (j:ℝ) (j + 1))ᶜ ∩ s) ×ˢ (univ : Set ℝ)) :=
    Set.disjoint_left.2 fun p h h' => h'.1.1 h.1
  rw [h1, measure_union hd ((measurableSet_Ioc.compl.inter hs).prod .univ), Measure.prod_prod,
    Measure.prod_prod, law_bar hf hp hs, measure_univ, mul_one, inter_comm _ s, inter_comm _ s,
    ← Set.sdiff_eq, measure_inter_add_sdiff _ measurableSet_Ioc]

/-- The sample with the observations in the interval drawn again. -/
def resample (j : ℤ) (Z Y : Fin n → ℝ) (i : Fin n) : ℝ := redraw j (Z i, Y i)

theorem measurable_resample (j : ℤ) :
    Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => resample j p.1 p.2 :=
  Measurable.of_eval fun i => (measurable_redraw j).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem resample_law (hf : WeakDensity f) (hp : 0 < pj f j)
    (hg : IsProbabilityMeasure (law1 (bar f j (pj f j)))) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    sampleLaw f n E = ∫⁻ Z, sampleLaw (bar f j (pj f j)) n {Y | resample j Z Y ∈ E} ∂sampleLaw f n := by
  have : IsProbabilityMeasure (law1 f) := hf.isProbability
  set g := bar f j (pj f j)
  have h1 := measurePreserving_pi (fun _ : Fin n => (law1 f).prod (law1 g)) (fun _ => law1 f)
    fun _ => redraw_law hf hp
  have h2 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => law1 f)
    fun _ => law1 g).symm
  have h3 := h1.comp h2
  have h4 := h3.measure_preimage hE.nullMeasurableSet
  have : IsProbabilityMeasure (sampleLaw g n) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin n => law1 g); infer_instance
  have : IsProbabilityMeasure (sampleLaw f n) := hf.isProbability_sample n
  change Measure.pi (fun _ : Fin n => law1 f) E = _
  rw [← h4]
  change ((sampleLaw f n).prod (sampleLaw g n)) _ = _
  rw [Measure.prod_apply (h3.measurable hE)]
  rfl

/-- If the conditional probability is at most δ for all Z off a set, then so is the probability. -/
theorem resample_bound (hf : WeakDensity f) (hp : 0 < pj f j)
    (hg : IsProbabilityMeasure (law1 (bar f j (pj f j)))) {E B : Set (Fin n → ℝ)}
    (hE : MeasurableSet E) {δ : ℝ≥0∞}
    (h : ∀ Z ∉ B, sampleLaw (bar f j (pj f j)) n {Y | resample j Z Y ∈ E} ≤ δ) :
    sampleLaw f n E ≤ sampleLaw f n B + δ := by
  have : IsProbabilityMeasure (sampleLaw f n) := hf.isProbability_sample n
  have : IsProbabilityMeasure (sampleLaw (bar f j (pj f j)) n) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin n => law1 (bar f j (pj f j))); infer_instance
  rw [resample_law hf hp hg hE]
  set B' := toMeasurable (sampleLaw f n) B
  calc _ ≤ ∫⁻ Z, (B'.indicator (fun _ => 1) Z + δ) ∂sampleLaw f n := by
        refine lintegral_mono fun Z => ?_
        by_cases hZ : Z ∈ B'
        · rw [indicator_of_mem hZ]; exact prob_le_one.trans le_self_add
        · rw [indicator_of_notMem hZ, zero_add]
          exact h Z fun h' => hZ (subset_toMeasurable _ _ h')
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator (measurableSet_toMeasurable _ _)]
        simp

/-! ## Only the coordinates in the interval matter -/

/-- The indices of the observations in the interval. -/
def inside (j : ℤ) (Z : Fin n → ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i => Z i ∈ Ioc (j:ℝ) (j + 1)

theorem mem_inside {Z : Fin n → ℝ} {i : Fin n} : i ∈ inside j Z ↔ Z i ∈ Ioc (j:ℝ) (j + 1) := by
  simp [inside]

/-- The number of observations in the interval. -/
def num (j : ℤ) (Z : Fin n → ℝ) : ℕ := (inside j Z).card

/-- Insert j + y at the places in the interval. -/
def fill (j : ℤ) (Z : Fin n → ℝ) (y : Fin (num j Z) → ℝ) (i : Fin n) : ℝ :=
  if h : i ∈ inside j Z then j + y (((inside j Z).orderIsoOfFin rfl).symm ⟨i, h⟩) else Z i

theorem resample_eq_fill (Z Y : Fin n → ℝ) :
    resample j Z Y = fill j Z fun k => Y ((inside j Z).orderIsoOfFin rfl k) := by
  ext i
  by_cases h : i ∈ inside j Z
  · rw [fill, dite_eq_left h, OrderIso.apply_symm_apply, resample, redraw,
      ite_eq_left (mem_inside.1 h)]
  · rw [fill, dite_eq_right h, resample, redraw, ite_eq_right fun h' => h (mem_inside.2 h')]

theorem sub_law {g : ℝ → ℝ} (hg : IsProbabilityMeasure (law1 g)) {N : ℕ} {e : Fin N → Fin n}
    (he : Function.Injective e) : MeasurePreserving (fun Y : Fin n → ℝ => fun k => Y (e k))
      (sampleLaw g n) (sampleLaw g N) := by
  have h0 : IsProbabilityMeasure (Measure.pi fun _ : Fin n => law1 g) := inferInstance
  have h1 : iIndepFun (fun (i : Fin n) (Y : Fin n → ℝ) => Y i) (Measure.pi fun _ : Fin n => law1 g) :=
    iIndepFun_pi (μ := fun _ : Fin n => law1 g) (X := fun _ => id) fun _ => aemeasurable_id
  have h2 := (h1.precomp he).map_fun_eq_pi_map fun k => (measurable_pi_apply (e k)).aemeasurable
  refine ⟨Measurable.of_eval fun k => measurable_pi_apply (e k), ?_⟩
  change Measure.map _ (Measure.pi fun _ : Fin n => law1 g) = Measure.pi fun _ : Fin N => law1 g
  rw [h2]
  congr 1; ext1 k
  exact (measurePreserving_eval (fun _ : Fin n => law1 g) (e k)).map_eq

theorem measurable_fill (j : ℤ) (Z : Fin n → ℝ) : Measurable (fill j Z) := by
  refine Measurable.of_eval fun i => ?_
  unfold fill
  by_cases h : i ∈ inside j Z
  · simp only [dite_eq_left h]; exact (measurable_pi_apply _).const_add _
  · simp only [dite_eq_right h]; exact measurable_const

/-- The conditional probability in terms of `num j Z` independent draws from g. -/
theorem fill_law {g : ℝ → ℝ} (hg : IsProbabilityMeasure (law1 g)) (Z : Fin n → ℝ)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    sampleLaw g n {Y | resample j Z Y ∈ E} = sampleLaw g (num j Z) {y | fill j Z y ∈ E} := by
  have h := sub_law hg (e := fun k => ((inside j Z).orderIsoOfFin rfl k : Fin n))
    (Subtype.val_injective.comp (OrderIso.injective _))
  refine Eq.trans ?_ (h.measure_preimage (measurable_fill j Z hE).nullMeasurableSet)
  congr 1; ext Y
  rw [mem_ofPred_eq, resample_eq_fill]; rfl

/-- Counting in a set A: the observations outside the interval and the new ones. -/
theorem fill_count (Z : Fin n → ℝ) (y : Fin (num j Z) → ℝ) (A : Set ℝ) [DecidablePred (· ∈ A)] :
    ∑ i, (if fill j Z y i ∈ A then (1:ℝ) else 0) =
      (∑ i ∈ (inside j Z)ᶜ, if Z i ∈ A then (1:ℝ) else 0) + ∑ k, if (j:ℝ) + y k ∈ A then (1:ℝ) else 0 := by
  rw [← Finset.sum_add_sum_compl (inside j Z), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [fill, dite_eq_right (Finset.mem_compl.1 hi)]
  · rw [← Finset.sum_coe_sort (inside j Z)]
    rw [← Equiv.sum_comp ((inside j Z).orderIsoOfFin rfl).toEquiv]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h : (((inside j Z).orderIsoOfFin rfl k : inside j Z) : Fin n) ∈ inside j Z :=
      ((inside j Z).orderIsoOfFin rfl k).2
    have e : fill j Z y ((inside j Z).orderIsoOfFin rfl k : inside j Z) = j + y k := by
      rw [fill, dite_eq_left h]
      exact congrArg (fun k => (j:ℝ) + y k) (OrderIso.symm_apply_apply _ k)
    change (if fill j Z y ((inside j Z).orderIsoOfFin rfl k : inside j Z) ∈ A then (1:ℝ) else 0) = _
    rw [e]

end OracleCount.RegularSecond.LineGap
