module

public import TameBins.GreedySample

/-!
# The greedy rule in a window of a Poisson sample

If the time `G` maps the law of the observations to the uniform law on `(0, r]`, then the
observations with a time in a window `(a, a + T]` look like the partial sums of exponential gaps.
So the greedy bins that start at `a` follow the law of large numbers, uniformly in `r`, `a`, `G` and
the law of the observations.
-/

open MeasureTheory ProbabilityTheory Set Filter Real OracleCount
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Greedy

/-! ### Windows -/

/-- Move `(a, r]` to the start of `(0, r]`, and `(0, a]` to its end. -/
def turn (a r u : ℝ) : ℝ :=
  if u ∈ Ioc 0 a then u + (r - a) else if u ∈ Ioc a r then u - a else 0

theorem measurable_turn (a r : ℝ) : Measurable (turn a r) :=
  Measurable.ite measurableSet_Ioc (by fun_prop)
    (Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const)

theorem map_turn {a : ℝ} {r : ℝ≥0} (ha : 0 ≤ a) (har : a ≤ r) :
    (unif r).map (turn a r) = unif r := by
  have hm := measurable_turn a r
  rw [unif, Measure.map_smul _ hm.aemeasurable]
  congr 1
  ext S hS
  have h1 : Ioc (0:ℝ) r = Ioc 0 a ∪ Ioc a r := (Ioc_union_Ioc_eq_Ioc ha har).symm
  have h2 : Ioc (0:ℝ) r = Ioc 0 (r - a) ∪ Ioc (r - a) r :=
    (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  have d1 : Disjoint (Ioc (0:ℝ) a) (Ioc a r) := Ioc_disjoint_Ioc_of_le le_rfl
  have d2 : Disjoint (Ioc (0:ℝ) (r - a)) (Ioc (r - a) r) := Ioc_disjoint_Ioc_of_le le_rfl
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS), Measure.restrict_apply hS]
  nth_rw 1 [h1]
  nth_rw 1 [h2]
  rw [inter_union_distrib_left, inter_union_distrib_left,
    measure_union (d1.mono inter_subset_right inter_subset_right) ((hm hS).inter measurableSet_Ioc),
    measure_union (d2.mono inter_subset_right inter_subset_right) (hS.inter measurableSet_Ioc),
    add_comm]
  congr 1
  · rw [← measure_preimage_add_right volume (-a) (S ∩ Ioc 0 (r - a))]
    congr 1; ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨h, h3, h4⟩
      rw [turn, ite_eq_right (fun H => absurd H.2 (not_le.2 h3)), ite_eq_left ⟨h3, h4⟩] at h
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h3, h4⟩
      have h5 : a < u := by linarith
      have h6 : u ≤ r := by linarith
      refine ⟨?_, h5, h6⟩
      rw [turn, ite_eq_right (fun H => absurd H.2 (not_le.2 h5)), ite_eq_left ⟨h5, h6⟩]
      exact h
  · rw [← measure_preimage_add_right volume (r - a) (S ∩ Ioc (r - a) r)]
    congr 1; ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨h, h3, h4⟩
      rw [turn, ite_eq_left ⟨h3, h4⟩] at h
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h3, h4⟩
      have h5 : 0 < u := by linarith
      have h6 : u ≤ a := by linarith
      refine ⟨?_, h5, h6⟩
      rw [turn, ite_eq_left ⟨h5, h6⟩]
      exact h

/-- The points of `Y` in the window `(a, a + T]`, seen from `a`. -/
def window (Y : Set ℝ) (a T : ℝ) : Set ℝ := (· - a) '' (Y ∩ Ioc a (a + T))

theorem turn_window {a T r : ℝ} (hT : a + T ≤ r) (Y : Set ℝ) :
    turn a r '' Y ∩ Ioc 0 T = window Y a T := by
  ext v
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hv⟩
    by_cases h1 : u ∈ Ioc 0 a
    · rw [turn, ite_eq_left h1] at hv
      exact absurd hv.2 (not_le.2 (by linarith [h1.1]))
    · by_cases h2 : u ∈ Ioc a r
      · rw [turn, ite_eq_right h1, ite_eq_left h2] at hv ⊢
        exact ⟨u, ⟨hu, h2.1, by linarith [hv.2]⟩, rfl⟩
      · rw [turn, ite_eq_right h1, ite_eq_right h2] at hv
        exact absurd hv.1 (lt_irrefl _)
  · rintro ⟨u, ⟨hu, h1, h2⟩, rfl⟩
    refine ⟨⟨u, hu, ?_⟩, sub_pos.2 h1, by simp only; linarith⟩
    rw [turn, ite_eq_right fun H => absurd H.2 (not_le.2 h1), ite_eq_left ⟨h1, h2.trans hT⟩]

/-- **The observations in a window.** Any property of the times in `(a, a + T]`, seen from `a`, is
at most as likely as for the partial sums of exponential gaps in `(0, T]`. -/
theorem window_le {r : ℝ≥0} (hr : 0 < r) {μ : Measure ℝ} [IsProbabilityMeasure μ] {G : ℝ → ℝ}
    (hG : Measurable G) (hμ : μ.map G = unif r) {a T : ℝ} (ha : 0 ≤ a) (hT0 : 0 ≤ T)
    (hT : a + T ≤ r) (p : Set ℝ → Prop) :
    poissonSample μ r {x | p (window (G '' range x.2) a T)} ≤
      gapLaw {w | p (points w ∩ Ioc 0 T)} := by
  have hm := measurable_turn a r
  have h := poissonSample_time_le hr (hm.comp hG)
    (by rw [← Measure.map_map hm hG, hμ, map_turn ha (by linarith)]) fun X => p (X ∩ Ioc 0 T)
  simp only [image_comp, turn_window hT, inter_assoc] at h
  rwa [inter_eq_right.2 (Ioc_subset_Ioc_right (by linarith : T ≤ r))] at h

/-- For a law without atoms, `r` times the distribution function is such a time. -/
theorem map_scaled_cdf {r : ℝ≥0} (hr : 0 < r) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Measurable (fun x => r * CLT.lawTime μ x) ∧
      μ.map (fun x => r * CLT.lawTime μ x) = unif r := by
  have hc := (CLT.continuous_lawTime μ).measurable
  have hr' : (0:ℝ) < r := hr
  have hm : Measurable fun x : ℝ => (r:ℝ) * x := by fun_prop
  refine ⟨hc.const_mul _, ?_⟩
  have e : (fun x => r * CLT.lawTime μ x) = (fun x : ℝ => (r:ℝ) * x) ∘ CLT.lawTime μ := rfl
  rw [e, ← Measure.map_map hm hc, CLT.map_lawTime]
  ext S hS
  have h : (fun x : ℝ => (r:ℝ) * x) ⁻¹' S ∩ Ioc 0 1 =
      (fun x : ℝ => (r:ℝ) * x) ⁻¹' (S ∩ Ioc 0 (r:ℝ)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mul_pos_iff_of_pos_left hr',
      mul_le_iff_le_one_right hr']
  rw [Measure.map_apply hm hS, uniformTime, Measure.restrict_apply (hm hS), h,
    Real.volume_preimage_mul_left hr'.ne', unif, smul_apply, Measure.restrict_apply hS,
    abs_of_pos (inv_pos.2 hr'), ENNReal.ofReal_inv_of_pos hr', ENNReal.ofReal_coe_nnreal,
    smul_eq_mul]

/-! ### The law of large numbers in probability -/

theorem measurable_number (T : ℝ) : Measurable (number T) := by
  refine measurable_of_Ioi fun n => ?_
  have : number T ⁻¹' Ioi n = {w | cut (n + 1) w ≤ T} := by ext w; exact lt_number
  rw [this]
  exact measurableSet_le (Finset.measurable_fun_sum _ fun i _ => measurable_binLen i)
    measurable_const

private theorem measurable_index {α : Type*} [MeasurableSpace α] {N : α → ℕ} (hN : Measurable N)
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) : Measurable fun a => f (N a) a :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × α => f p.1 p.2) hf).comp
    (hN.prodMk measurable_id)

theorem measurable_numberOf (k : ℕ) (T : ℝ) : Measurable fun w => (numberOf k T w : ℝ) := by
  have h1 : ∀ i, Measurable fun w => if binSize i w = k then (1:ℝ) else 0 := fun i =>
    (measurable_of_countable fun j : ℕ => if j = k then (1:ℝ) else 0).comp (measurable_binSize i)
  have h2 := measurable_index (measurable_number T)
    fun n => Finset.measurable_fun_sum (Finset.range n) fun i _ => h1 i
  rwa [funext fun w => numberOf_eq k T w]

/-- The greedy bins of `X` in `(0, T]` follow the law of large numbers up to `ε`: there are about
`√e / 2 * T` of them, and about `√e / 2 * sparse k * T` with `k` points, for `1 ≤ k ≤ K`. -/
def Typical (ε : ℝ) (K : ℕ) (T : ℝ) (X : Set ℝ) : Prop :=
  ∃ l, Upto X T l ∧ |(l.length : ℝ) / T - √(exp 1) / 2| ≤ ε ∧
    ∀ k, 1 ≤ k → k ≤ K → |(sizeCount l k : ℝ) / T - √(exp 1) / 2 * sparse k| ≤ ε

theorem gapLaw_typical {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    Tendsto (fun T => gapLaw {w | ¬Typical ε K T (points w ∩ Ioc 0 T)}) atTop (𝓝 0) := by
  let A (T : ℝ) : Set (ℕ → ℝ) := {w | |(number T w : ℝ) / T - √(exp 1) / 2| ≤ ε ∧
    ∀ k, 1 ≤ k → k ≤ K → |(numberOf k T w : ℝ) / T - √(exp 1) / 2 * sparse k| ≤ ε}
  have hA : ∀ T, MeasurableSet (A T) := fun T => by
    have h1 : Measurable fun w => |(number T w : ℝ) / T - √(exp 1) / 2| := by
      have := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_number T)
      exact ((this.div_const _).sub_const _).norm
    have h2 : ∀ k, Measurable fun w => |(numberOf k T w : ℝ) / T - √(exp 1) / 2 * sparse k| :=
      fun k => (((measurable_numberOf k T).div_const _).sub_const _).norm
    simp only [A, ofPred_and, ofPred_forall]
    exact (measurableSet_le h1 measurable_const).inter (.iInter fun k => .iInter fun _ =>
      .iInter fun _ => measurableSet_le (h2 k) measurable_const)
  have hlim : ∀ᵐ w ∂gapLaw, ∀ᶠ T in atTop, w ∈ (A T)ᶜ ↔ w ∈ (∅ : Set (ℕ → ℝ)) := by
    filter_upwards [greedy_lln] with w hw
    have near : ∀ {f : ℝ → ℝ} {b : ℝ}, Tendsto f atTop (𝓝 b) → ∀ᶠ T in atTop, |f T - b| ≤ ε :=
      fun {f b} h => (h.eventually (Metric.closedBall_mem_nhds b hε)).mono fun T hT => hT
    have h2 : ∀ᶠ T in atTop, ∀ k ∈ Finset.Icc 1 K,
        |(numberOf k T w : ℝ) / T - √(exp 1) / 2 * sparse k| ≤ ε :=
      (Finset.eventually_all _).2 fun k hk => near (hw.2 k (Finset.mem_Icc.1 hk).1)
    filter_upwards [near hw.1, h2] with T h3 h4
    simp only [mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact ⟨h3, fun k hk1 hk2 => h4 k (Finset.mem_Icc.2 ⟨hk1, hk2⟩)⟩
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop .empty
    (fun T => (hA T).compl) hlim
  rw [measure_empty] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  refine measure_mono_ae ?_
  filter_upwards [ae_good] with w hw h1 h2
  refine h1 ⟨binList w (number T w), (hw.upto hT).congr ?_, ?_, fun k hk1 hk2 => ?_⟩
  · rw [inter_assoc, inter_self]
  · rw [length_binList]; exact h2.1
  · rw [sizeCount_binList]; exact h2.2 k hk1 hk2

/-- **Lemma 7 for a Poisson sample.** For a long window the greedy bins that start at its left end
follow the law of large numbers, with a probability near one that only depends on the length `T`. -/
theorem greedy_window {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (K : ℕ) : ∃ T₀ : ℝ, ∀ T, T₀ ≤ T →
    ∀ (r : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (G : ℝ → ℝ) (a : ℝ), 0 < r →
      Measurable G → μ.map G = unif r → 0 ≤ a → a + T ≤ r →
        (poissonSample μ r).real {x | ¬Typical ε K T (window (G '' range x.2) a T)} ≤ δ := by
  have h := (gapLaw_typical hε K).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 h
  refine ⟨max T₀ 0, fun T hT r μ _ G a hr hG hμ ha haT => ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
  exact (window_le hr hG hμ ha ((le_max_right _ _).trans hT) haT
    fun X => ¬Typical ε K T X).trans
    (hT₀ T ((le_max_left _ _).trans hT))

end TameBins.Greedy
