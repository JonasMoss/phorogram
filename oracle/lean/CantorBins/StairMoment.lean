module

public import CantorBins.StairCount
import Mathlib.Tactic

/-!
# The lemma on staircases

Let `g` be a density of the class on [0,1] without critical ends. A strictly increasing density `f`
close enough to `g` has only best lists with nearly `greatest g` bins: `stair_count` for each sample
outside of a small event, with a distance that depends on the sample, and `stair_error` with a
distance that does not depend on the sample and an error with a small second moment.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace CantorBins.Stair
open TameBins
open TameBins.Gap (IsBest cells)

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ} {K : ℕ} {J : Fin K → Set ℝ} {δ ε : ℝ}

/-- A strictly increasing density on [0,1] at most `δ` away from `g`. -/
structure NearTo (g : ℝ → ℝ) (δ : ℝ) (f : ℝ → ℝ) : Prop where
  density : Density f
  domain : IsDomain f (Icc 0 1)
  mono : StrictMonoOn f (Icc 0 1)
  close : ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ

theorem NearTo.weaken {δ' : ℝ} (h : NearTo g δ f) (hd : δ ≤ δ') : NearTo g δ' f :=
  ⟨h.density, h.domain, h.mono, fun x hx => (h.close x hx).trans hd⟩

/-! ## One sample -/

/-- **Best lists of nearby strictly increasing densities come from full best cores.** -/
theorem near_full (hg : Density g) (hn : 0 < n) (X : Fin n → ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ f, NearTo g δ f → ∀ c ∈ best f (Icc 0 1) X,
      ∃ s, IsBest g (Icc 0 1) X s ∧ cells n s = c ∧ Full X s := by
  by_contra! h
  choose f hf c hc hbad using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  -- one list occurs infinitely often
  obtain ⟨c₀, h1⟩ : ∃ c₀, ∃ᶠ k in atTop, c k = c₀ := by
    by_contra! h
    have h2 : ∀ᶠ k in atTop, ∀ d ∈ lists n, c k ≠ d :=
      (eventually_all_finite (finite_lists n)).2 fun d _ => h d
    obtain ⟨k, hk⟩ := h2.exists
    exact hk _ (best_subset (hc k)) rfl
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop h1
  obtain ⟨s, h3, h4, h5⟩ := full_limit hg hn (c := c₀) (f := fun k => f (φ k))
    (δ := fun k => 1 / ((φ k : ℝ) + 1))
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) (fun k => (hf _).density)
    (fun k => (hf _).mono) (fun k => (hf _).close) fun k => h2 k ▸ hc _
  exact hbad (φ 0) s h3 (h4.trans (h2 0).symm) h5

/-- **The lemma for one sample.** Outside of a small event, the best lists of all strictly
increasing densities close enough to `g` have at least `greatest g - ε√n` bins, and at most
`greatest g`. -/
theorem stair_count (hg : Shape g) (hD : IsDomain g (Icc 0 1)) (hc : NoCritical g)
    (hJ : Flats g J) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
      (samples g n).real S ≤ ε ∧ ∀ X ∉ S, ∃ δ : ℝ, 0 < δ ∧ ∀ f, NearTo g δ f →
        ∀ c ∈ best f (Icc 0 1) X, (greatest g (Icc 0 1) X : ℝ) - ε * √n ≤ c.length ∧
          c.length ≤ greatest g (Icc 0 1) X := by
  filter_upwards [full_count hg hD hc hJ hε, eventually_gt_atTop 0] with n ⟨S, h1, h2, h3⟩ hn
  refine ⟨S, h1, h2, fun X hX => ?_⟩
  obtain ⟨δ, h0, h4⟩ := near_full hg.density hn X
  refine ⟨δ, h0, fun f hf c hc => ?_⟩
  obtain ⟨s, h5, rfl, h6⟩ := h4 f hf c hc
  exact ⟨(h3 X hX).2 s h5 h6, le_greatest (h5.mem_best hg.density)⟩

/-! ## The same distance for most samples -/

theorem pi_ac {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ≪ ν) :
    ∀ n : ℕ, (Measure.pi fun _ : Fin n => μ) ≪ Measure.pi fun _ : Fin n => ν
  | 0 => by rw [Measure.pi_of_empty (fun _ => μ), Measure.pi_of_empty (fun _ => ν)]
  | n + 1 => by
    have e {ν : Measure ℝ} [IsProbabilityMeasure ν] : (Measure.pi fun _ : Fin (n + 1) => ν) =
        (ν.prod (Measure.pi fun _ : Fin n => ν)).map
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm :=
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm _).map_eq.symm
    rw [e, e]
    exact (h.prod (pi_ac h n)).map (MeasurableEquiv.measurable _)

/-- A strictly increasing density is positive on (0,1], so null sets of its samples are null sets
for all other densities on [0,1]. -/
theorem NearTo.ac (hf : NearTo g δ f) {h : ℝ → ℝ} (hh : Density h) (hD : IsDomain h (Icc 0 1))
    (n : ℕ) : samples h n ≪ samples f n := by
  have := hh.prob
  have := hf.density.prob
  refine pi_ac (Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_) n
  rw [law, withDensity_apply _ hS, setLIntegral_eq_zero_iff hS hf.density.meas.ennreal_ofReal] at h0
  rw [law, withDensity_apply _ hS, setLIntegral_eq_zero_iff hS hh.meas.ennreal_ofReal]
  filter_upwards [h0, Measure.ae_ne volume 0] with x h1 h2 hx
  have h3 := ENNReal.ofReal_eq_zero.1 (h1 hx)
  have h4 : x ∉ Icc (0 : ℝ) 1 := fun hI => by
    have := hf.mono (left_mem_Icc.2 zero_le_one) hI (lt_of_le_of_ne hI.1 (Ne.symm h2))
    linarith [hf.density.nonneg 0]
  rw [hD.support x h4]; simp

/-- From a distance for each sample to one distance for most samples. -/
theorem one_dist (hg : Density g) {Bad : (ℝ → ℝ) → Set (Fin n → ℝ)}
    (hm : ∀ f, NearTo g 1 f → NullMeasurableSet (Bad f) (samples g n))
    (h : ∀ᵐ X ∂samples g n, ∃ δ : ℝ, 0 < δ ∧ ∀ f, NearTo g δ f → X ∉ Bad f) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ f, NearTo g δ f → (samples g n).real (Bad f) ≤ κ := by
  have := hg.prob_samples n
  by_contra! h1
  have h1 (k : ℕ) := h1 (1 / ((k : ℝ) + 1)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  choose f hf hb using h1
  have hm' (k) : NullMeasurableSet (Bad (f k)) (samples g n) :=
    hm _ ((hf k).weaken (by rw [div_le_one (by positivity)]
                            linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  let T (j : ℕ) : Set (Fin n → ℝ) := ⋃ k, Bad (f (j + k))
  have hT := tendsto_measure_iInter_atTop (μ := samples g n) (s := T)
    (fun j => NullMeasurableSet.iUnion fun k => hm' _)
    (fun i j hij => iUnion_subset fun k => subset_iUnion_of_subset (j - i + k) (by
      rw [← add_assoc, Nat.add_sub_cancel' hij])) ⟨0, measure_ne_top _ _⟩
  have h0 : samples g n (⋂ j, T j) = 0 := by
    refine measure_mono_null (fun X hX => ?_) (ae_iff.1 h)
    simp only [mem_ofPred_eq]
    rintro ⟨δ, h2, h3⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt h2
    obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hX j)
    refine h3 _ ((hf (j + k)).weaken (le_trans ?_ hj.le)) hk
    push_cast
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  rw [h0] at hT
  obtain ⟨j, hj⟩ := (hT.eventually_lt_const (ENNReal.ofReal_pos.2 hκ)).exists
  have h2 : samples g n (Bad (f j)) < ENNReal.ofReal κ :=
    (measure_mono (subset_iUnion_of_subset 0 (by simp))).trans_lt hj
  exact lt_asymm (hb j) (by
    rw [measureReal_def]; exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 h2)

/-! ## Second moments -/

theorem greatest_le (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) : greatest f D X ≤ n := by
  rcases (best f D X).eq_empty_or_nonempty with h | h
  · simp [greatest, h]
  · obtain ⟨c, h1, h2⟩ := exists_greatest h
    exact h2 ▸ best_length h1

/-- The squares of the gap are uniformly integrable, on the scale `n`. -/
theorem gap_ui (hg : Shape g) (hD : IsDomain g (Icc 0 1)) (hc : NoCritical g) (hJ : Flats g J)
    (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      (samples g n).real S ≤ η → ∫ X in S, ((greatest g (Icc 0 1) X : ℝ) - least g (Icc 0 1) X) ^ 2
        ∂samples g n ≤ ε * n := by
  have hd := hg.density
  have hG := gapTo_sum (gapLaw_plain hg hD hc) hJ
  set ν := (Measure.pi fun _ : Fin K => rayleigh).map fun z => ∑ k, √((law g).real (J k)) * z k
  have hν : Integrable (fun z => z ^ 2) ν := by
    have hs : Measurable fun z : Fin K → ℝ => ∑ k, √((law g).real (J k)) * z k := by fun_prop
    rw [integrable_map_measure (by fun_prop) hs.aemeasurable]
    refine (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).1 (memLp_finsetSum _ fun k _ => ?_)
    have h2 : MemLp id 2 rayleigh :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 FlatPiece.rayleigh_sq
    exact (h2.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin K => rayleigh) k)).const_mul _
  let φ (M z : ℝ) : ℝ := max (z ^ 2 - M) 0
  have hφc (M) : Continuous (φ M) := by fun_prop
  have l1 : Tendsto (fun M : ℕ => ∫ z, φ M z ∂ν) atTop (𝓝 (∫ _, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => z ^ 2)
      (fun M => (hφc _).aestronglyMeasurable) hν (fun M => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) (sq_nonneg z)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (z ^ 2)] with M hM
      exact (max_eq_right (by linarith)).symm
  rw [integral_zero] at l1
  obtain ⟨M, hM⟩ := (l1.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)).exists
  have l2 := hG.2 (φ M) (hφc _) ⟨1, fun z => by
    rw [abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs, sq_abs]
    exact max_le (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) (by positivity)⟩
  refine ⟨ε / (4 * (M + 1)), by positivity, ?_⟩
  filter_upwards [l2.eventually_lt_const hM, eventually_gt_atTop 0] with n h1 hn S hS hSη
  have := hd.prob_samples n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set G : (Fin n → ℝ) → ℝ := fun X => (greatest g (Icc 0 1) X : ℝ) - least g (Icc 0 1) X
  have hGm : AEMeasurable (fun X => G X / √n) (samples g n) := hG.1 n
  have hGb (X) : |G X| ≤ n := by
    have a1 : (greatest g (Icc 0 1) X : ℝ) ≤ n := by exact_mod_cast greatest_le _ _ _
    have a2 : (least g (Icc 0 1) X : ℝ) ≤ greatest g (Icc 0 1) X := by
      rcases (best g (Icc 0 1) X).eq_empty_or_nonempty with h | ⟨c, h⟩
      · simp [greatest, least, h]
      · exact_mod_cast (least_le h).trans (le_greatest h)
    rw [abs_of_nonneg (by simp only [G]; linarith)]
    simp only [G]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ least g (Icc 0 1) X)]
  have e (X) : (G X / √n) ^ 2 = G X ^ 2 / n := by rw [div_pow, Real.sq_sqrt hn'.le]
  have i1 : Integrable (fun X => φ M (G X / √n)) (samples g n) := by
    refine Integrable.of_bound ((hφc _).measurable.comp_aemeasurable hGm).aestronglyMeasurable n
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ hn'.le
    rw [e, sub_le_iff_le_add, div_le_iff₀ hn']
    have := sq_le_sq' (by linarith [abs_le.1 (hGb X)] : -(n : ℝ) ≤ G X) (abs_le.1 (hGb X)).2
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have h2 : ∫ X in S, (G X / √n) ^ 2 ∂samples g n ≤ M * (samples g n).real S +
      ∫ X, φ M (G X / √n) ∂samples g n := by
    have i2 : IntegrableOn (fun X => (G X / √n) ^ 2) S (samples g n) := by
      refine (Integrable.of_bound (hGm.pow_const 2).aestronglyMeasurable n
        (ae_of_all _ fun X => ?_)).integrableOn
      rw [Real.norm_of_nonneg (sq_nonneg _), e, div_le_iff₀ hn', ← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hGb X) 2
    calc _ ≤ ∫ X in S, ((M : ℝ) + φ M (G X / √n)) ∂samples g n :=
          integral_mono i2 ((integrable_const _).add i1).integrableOn fun X => by
            have := le_max_left ((G X / √n) ^ 2 - M) 0
            simp only [φ]; linarith
      _ = M * (samples g n).real S + ∫ X in S, φ M (G X / √n) ∂samples g n := by
          rw [integral_add (integrable_const _) i1.integrableOn, setIntegral_const, smul_eq_mul,
            mul_comm]
      _ ≤ _ := by
          exact add_le_add le_rfl (setIntegral_le_integral i1
            (ae_of_all _ fun X => le_max_right ((G X / √n) ^ 2 - M) 0))
  simp only [e] at h2
  rw [integral_div, div_le_iff₀ hn'] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hn'.le)
  have h3 : M * (samples g n).real S ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left hSη (Nat.cast_nonneg M)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h1 : ∫ X, φ M (G X / √n) ∂samples g n < ε / 4 := h1
  linarith

/-- **The lemma with second moments.** The error `E` has a small second moment, and one distance `δ`
is enough outside of an event as small as we like. -/
theorem stair_error (hg : Shape g) (hD : IsDomain g (Icc 0 1)) (hc : NoCritical g)
    (hJ : Flats g J) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ E : (Fin n → ℝ) → ℝ,
      MemLp E 2 (samples g n) ∧ ∫ X, E X ^ 2 ∂samples g n ≤ ε * n ∧ ∀ κ : ℝ, 0 < κ →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ f, NearTo g δ f → ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
          (samples g n).real S ≤ κ ∧ ∀ X ∉ S, (∀ i, X i ∈ Icc (0 : ℝ) 1) ∧
            (greatest g (Icc 0 1) X : ℝ) - E X ≤ least f (Icc 0 1) X ∧
              greatest f (Icc 0 1) X ≤ greatest g (Icc 0 1) X := by
  classical
  have hd := hg.density
  obtain ⟨η, hη, h1⟩ := gap_ui hg hD hc hJ (ε := ε / 2) (by positivity)
  let ε' : ℝ := min η (min 1 (ε / 2))
  have hε' : 0 < ε' := by positivity
  filter_upwards [h1, stair_count hg hD hc hJ hε', eventually_gt_atTop 0] with
    n h1 ⟨S, s1, s2, s3⟩ hn
  have := hd.prob_samples n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set μ := samples g n
  set G : (Fin n → ℝ) → ℝ := fun X => (greatest g (Icc 0 1) X : ℝ) - least g (Icc 0 1) X with hGdef
  have hGm : AEMeasurable G μ := by
    have hm : Measurable ((↑) : ℕ → ℝ) := measurable_of_countable _
    exact (hm.comp_aemeasurable (aemeasurable_greatest hd hD n)).sub
      (hm.comp_aemeasurable (aemeasurable_least hd hD n))
  have hGL : MemLp G 2 μ := by
    refine MemLp.of_bound hGm.aestronglyMeasurable (n + n) (ae_of_all _ fun X => ?_)
    have a1 : (greatest g (Icc 0 1) X : ℝ) ≤ n := by exact_mod_cast greatest_le _ _ _
    have a2 : (least g (Icc 0 1) X : ℝ) ≤ greatest g (Icc 0 1) X := by
      rcases (best g (Icc 0 1) X).eq_empty_or_nonempty with h | ⟨c, h⟩
      · simp [greatest, least, h]
      · exact_mod_cast (least_le h).trans (le_greatest h)
    refine (abs_sub _ _).trans ?_
    rw [Nat.abs_cast, Nat.abs_cast]; linarith
  let E (X : Fin n → ℝ) : ℝ := S.indicator G X + Sᶜ.indicator (fun _ => ε' * √n) X
  have hE : MemLp E 2 μ := (hGL.indicator s1.nullMeasurableSet).add
    ((memLp_const _).indicator s1.compl.nullMeasurableSet)
  have E1 {X} (h : X ∈ S) : E X = G X := by simp [E, h]
  have E2 {X} (h : X ∉ S) : E X = ε' * √n := by simp [E, h]
  refine ⟨E, hE, ?_, fun κ hκ => ?_⟩
  · have e : (fun X => E X ^ 2) = fun X => S.indicator (fun X => G X ^ 2) X +
        Sᶜ.indicator (fun _ => (ε' * √n) ^ 2) X := by
      funext X; by_cases h : X ∈ S <;> simp [E, h]
    rw [e, integral_add (hGL.integrable_sq.indicator s1) ((integrable_const _).indicator s1.compl),
      integral_indicator s1, integral_indicator s1.compl, setIntegral_const, smul_eq_mul, mul_pow,
      Real.sq_sqrt hn'.le]
    have h2 := h1 S s1 (s2.trans (min_le_left _ _))
    have h3 : μ.real Sᶜ ≤ 1 := measureReal_le_one
    have h4 : ε' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h5 : ε' ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h6 : ε' ^ 2 ≤ ε / 2 := by nlinarith
    have h7 : μ.real Sᶜ * (ε' ^ 2 * n) ≤ 1 * (ε / 2 * n) := by gcongr
    linarith
  -- one distance
  let Bad (f : ℝ → ℝ) : Set (Fin n → ℝ) := {X | (least f (Icc 0 1) X : ℝ) <
    greatest g (Icc 0 1) X - E X} ∪ {X | greatest g (Icc 0 1) X < greatest f (Icc 0 1) X}
  have hm (f) (hf : NearTo g 1 f) : NullMeasurableSet (Bad f) μ := by
    have hm : Measurable ((↑) : ℕ → ℝ) := measurable_of_countable _
    have ac := hf.ac hd hD n
    have a1 := (aemeasurable_least hf.density hf.domain n).mono_ac ac
    have a2 := (aemeasurable_greatest hf.density hf.domain n).mono_ac ac
    have a3 := aemeasurable_greatest hd hD n
    exact (nullMeasurableSet_lt (hm.comp_aemeasurable a1)
      ((hm.comp_aemeasurable a3).sub hE.aestronglyMeasurable.aemeasurable)).union
        (nullMeasurableSet_lt a3 a2)
  have hae := ae_mem hd hD n
  obtain ⟨δ, d0, d1, d2⟩ := one_dist hd hm (κ := κ) (by
    filter_upwards [hae] with X hX
    by_cases hXS : X ∈ S
    · obtain ⟨δ, d0, h2⟩ := stable n g hd hD X hX
      refine ⟨δ, d0, fun f hf hb => ?_⟩
      have h3 := h2 f hf.density hf.domain hf.close
      obtain ⟨c, c1, c2⟩ := exists_least (best_nonempty hf.density hf.domain hX)
      obtain ⟨c', c3, c4⟩ := exists_greatest (best_nonempty hf.density hf.domain hX)
      rcases hb with hb | hb
      · have hb : (least f (Icc 0 1) X : ℝ) < greatest g (Icc 0 1) X - E X := hb
        rw [E1 hXS, ← c2] at hb
        have : (least g (Icc 0 1) X : ℝ) ≤ c.length := by exact_mod_cast least_le (h3 c1)
        simp only [G] at hb; linarith
      · exact absurd (le_greatest (h3 c3)) (not_le.2 (by rw [c4]; exact hb))
    · obtain ⟨δ, d0, h2⟩ := s3 X hXS
      refine ⟨δ, d0, fun f hf hb => ?_⟩
      obtain ⟨c, c1, c2⟩ := exists_least (best_nonempty hf.density hf.domain hX)
      obtain ⟨c', c3, c4⟩ := exists_greatest (best_nonempty hf.density hf.domain hX)
      rcases hb with hb | hb
      · have hb : (least f (Icc 0 1) X : ℝ) < greatest g (Icc 0 1) X - E X := hb
        rw [E2 hXS, ← c2] at hb
        exact absurd (h2 f hf c c1).1 (not_le.2 hb)
      · exact absurd (h2 f hf c' c3).2 (not_le.2 (by rw [c4]; exact hb))) hκ
  refine ⟨δ, d0, d1, fun f hf => ⟨toMeasurable μ (Bad f ∪ {X | ¬ ∀ i, X i ∈ Icc (0 : ℝ) 1}),
    measurableSet_toMeasurable _ _, ?_, fun X hX => ?_⟩⟩
  · rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
    refine (measureReal_union_le _ _).trans ?_
    have : μ.real {X | ¬ ∀ i, X i ∈ Icc (0 : ℝ) 1} = 0 := by rw [measureReal_def, ae_iff.1 hae]; rfl
    rw [this, add_zero]; exact d2 f hf
  · have hX : ¬ X ∈ Bad f ∪ {X | ¬ ∀ i, X i ∈ Icc (0 : ℝ) 1} :=
      fun h => hX (subset_toMeasurable μ _ h)
    simp only [Bad, mem_union, mem_ofPred_eq, not_or, not_lt, not_not] at hX
    exact ⟨hX.2, hX.1.1, hX.1.2⟩

end CantorBins.Stair
