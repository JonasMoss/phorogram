module

public import TameBins.SureRates
public import TameBins.GreedyWindow
import Mathlib.Tactic

/-!
# The greedy bins, off events with exponentially small probability

`iid_dev`: the mean of independent observations with an exponential moment. `typical_rare`: the law of
large numbers for the greedy bins of exponential gaps, with an exponential bound.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Greedy

/-! ### Independent observations -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}

theorem iid_above (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) {r : ℝ} (hr : 0 < r)
    (he : ∀ t, |t| < r → Integrable (fun ω => Real.exp (t * X 0 ω)) μ) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∀ N : ℕ, μ.real {ω | N * ((∫ ω, X 0 ω ∂μ) + η) ≤
      ∑ i ∈ Finset.range N, X i ω} ≤ q ^ N := by
  set m := ∫ ω, X 0 ω ∂μ
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (X 0) μ) := by
    refine mem_interior.2 ⟨Ioo (-r) r, fun t ht => he t (abs_lt.2 ht), isOpen_Ioo, ?_⟩
    exact ⟨by linarith, hr⟩
  have h1 : HasDerivAt (fun t => mgf (X 0) μ t * Real.exp (-(t * (m + η)))) (-η) 0 := by
    have a1 : HasDerivAt (mgf (X 0) μ) m 0 := by
      have := (differentiableAt_mgf h0).hasDerivAt
      rwa [deriv_mgf_zero h0] at this
    have a2 : HasDerivAt (fun t : ℝ => Real.exp (-(t * (m + η)))) (-(m + η)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (m + η)).neg).exp
      simpa using this
    have := a1.mul a2
    simp only [mgf_zero, zero_mul, neg_zero, Real.exp_zero, mul_one, one_mul] at this
    exact this.congr_deriv (by ring)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), mgf (X 0) μ t * Real.exp (-(t * (m + η))) < 1 := by
    have h3 := (hasDerivAt_iff_tendsto_slope.1 h1).mono_left
      (nhdsWithin_mono (0 : ℝ)
      (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => mem_compl_singleton_iff.2 (ne_of_gt ht)))
    filter_upwards [h3.eventually_lt_const (show -η < 0 by linarith), self_mem_nhdsWithin]
      with t ht ht0
    have ht0 : 0 < t := ht0
    rw [slope_def_field, sub_zero] at ht
    have h4 := (div_lt_iff₀ ht0).1 ht
    simp only [mgf_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at h4
    linarith
  obtain ⟨t, h3, ht0, htr⟩ := (h2.and (Ioo_mem_nhdsGT hr)).exists
  have hint := he t (by rwa [abs_of_pos ht0])
  refine ⟨_, ⟨mul_pos (mgf_pos hint) (Real.exp_pos _), h3⟩, fun N => ?_⟩
  have hint' : ∀ i, Integrable (fun ω => Real.exp (t * X i ω)) μ := fun i =>
    ((hd i).comp (u := fun x => Real.exp (t * x)) (by fun_prop)).integrable_iff.2 hint
  have hs : (fun ω => ∑ i ∈ Finset.range N, X i ω) = ∑ i ∈ Finset.range N, X i := by
    ext ω; simp
  have h4 := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ i ∈ Finset.range N, X i ω)
    (N * (m + η)) ht0.le (by
      have := hi.integrable_exp_mul_sum (s := Finset.range N) (t := t) hm fun i _ => hint' i
      simpa only [Finset.sum_apply] using this)
  refine h4.trans_eq ?_
  rw [hs, hi.mgf_sum hm, Finset.prod_congr rfl fun i _ =>
    congrFun (mgf_congr_identDistrib (hd i)) t, Finset.prod_const, Finset.card_range, mul_pow,
    ← Real.exp_natCast_mul, mul_comm]
  congr 2; ring

/-- **The mean of independent observations** with an exponential moment. -/
theorem iid_dev (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) {r : ℝ} (hr : 0 < r)
    (he : ∀ t, |t| < r → Integrable (fun ω => Real.exp (t * X 0 ω)) μ) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∀ N : ℕ, μ.real {ω | ¬|∑ i ∈ Finset.range N, X i ω -
      N * ∫ ω, X 0 ω ∂μ| ≤ N * η} ≤ 2 * q ^ N := by
  obtain ⟨q, hq, h1⟩ := iid_above hm hi hd hr he hη
  obtain ⟨q', hq', h2⟩ := iid_above (X := fun i ω => -X i ω) (fun i => (hm i).neg)
    (hi.comp (fun _ x => -x) fun _ => measurable_neg) (fun i => (hd i).comp measurable_neg) hr
    (fun t ht => by simpa using he (-t) (by rwa [abs_neg])) hη
  refine ⟨max q q', ⟨hq.1.trans_le (le_max_left _ _), max_lt hq.2 hq'.2⟩, fun N => ?_⟩
  have h3 := (h1 N).trans (pow_le_pow_left₀ hq.1.le (le_max_left q q') N)
  have h4 := (h2 N).trans (pow_le_pow_left₀ hq'.1.le (le_max_right q q') N)
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h3 h4).trans_eq (by ring)))
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_le, Finset.sum_neg_distrib, integral_neg] at hc
  exact hω (abs_le.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩)

end

/-! ### The greedy bins -/

theorem exp_len {t : ℝ} (ht : |t| < 1 / 8) :
    Integrable (fun w => Real.exp (t * len w)) gapLaw := by
  have h1 : Integrable (fun x => Real.exp (1 / 4 * x)) (expMeasure 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => (Real.exp_pos _).le),
      lintegral_expMeasure (by fun_prop)]
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(3 / 4) * x)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have h3 := h2.2
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => (Real.exp_pos _).le)] at h3
    refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) h3
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have h2 := (integrable_first h1).1
  have h3 : Integrable (fun w => Real.exp (1 / 8 * (size w : ℝ))) gapLaw := by
    have h5 : Real.exp (1 / 8) * rho < 1 := by
      have h6 : (Real.exp (1 / 8) * Real.exp (1 / 2)) ^ 8 < 2 ^ 8 := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]
        have : Real.exp ((8 : ℕ) * (1 / 8 + 1 / 2)) = Real.exp 1 ^ 5 := by
          rw [← Real.exp_natCast_mul]; norm_num
        rw [this]
        calc Real.exp 1 ^ 5 ≤ 3 ^ 5 :=
              pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 5
          _ < 2 ^ 8 := by norm_num
      have h7 := lt_of_pow_lt_pow_left₀ 8 (by norm_num) h6
      unfold rho; linarith
    have h6 : Summable fun j : ℕ => Real.exp (1 / 8 * ((j + 1 : ℕ) : ℝ)) * sparse (j + 1) := by
      refine .of_nonneg_of_le (fun j => mul_nonneg (Real.exp_pos _).le (sparse_nonneg _))
        (fun j => ?_) ((summable_geometric_of_lt_one (mul_pos (Real.exp_pos _) rho_pos).le
          h5).mul_left (Real.exp (1 / 8) * big))
      refine (mul_le_mul_of_nonneg_left (sparse_le j) (Real.exp_pos _).le).trans_eq ?_
      rw [show Real.exp (1 / 8 * ((j + 1 : ℕ) : ℝ)) = Real.exp (1 / 8) ^ j * Real.exp (1 / 8) by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring, mul_pow]
      ring
    exact (integrable_size (f := fun k => Real.exp (1 / 8 * (k : ℝ)))
      (fun k => (Real.exp_pos _).le) h6.hasSum).1
  refine ((h2.add h3).const_mul (Real.exp (1 / 16))).mono'
    (measurable_len.const_mul t).exp.aestronglyMeasurable ?_
  filter_upwards [ae_pos_gapLaw] with w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have g0 := hw 0
  have g1 : len w ≤ w 0 + 1 / 2 + size w / 2 := by
    rw [len, lenOf]
    have : ((size w - 1 : ℕ) : ℝ) ≤ size w := by exact_mod_cast Nat.sub_le _ _
    linarith [max_le (show w 0 ≤ w 0 + 1 / 2 by linarith) (show (1 / 2 : ℝ) ≤ w 0 + 1 / 2 by
      linarith)]
  have g2 : t * len w ≤ 1 / 8 * len w :=
    mul_le_mul_of_nonneg_right ((le_abs_self t).trans ht.le)
      (by linarith [half_le_len w])
  have g3 : Real.exp (t * len w) ≤ Real.exp (1 / 16) * (Real.exp (1 / 8 * w 0) *
      Real.exp (1 / 16 * size w)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  refine g3.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have g4 : Real.exp (1 / 4 * w 0) = Real.exp (1 / 8 * w 0) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have g5 : Real.exp (1 / 8 * (size w : ℝ)) = Real.exp (1 / 16 * size w) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  simp only [Pi.add_apply]
  rw [g4, g5]
  nlinarith [sq_nonneg (Real.exp (1 / 8 * w 0) - Real.exp (1 / 16 * size w)),
    Real.exp_pos (1 / 8 * w 0), Real.exp_pos (1 / 16 * (size w : ℝ))]

/-- The length of `N` greedy bins. -/
theorem cut_dev {η : ℝ} (hη : 0 < η) : ∃ q ∈ Ioo (0 : ℝ) 1, ∀ N : ℕ,
    gapLaw.real {w | ¬|cut N w - N * (2 * Real.exp (-(1 / 2)))| ≤ N * η} ≤ 2 * q ^ N := by
  have h := iid_dev (X := binLen) measurable_binLen (iIndepFun_bins.comp (fun _ p => p.2)
    fun _ => measurable_snd) (fun i => (identDistrib_bins i).comp measurable_snd)
    (show (0 : ℝ) < 1 / 8 by norm_num) (fun t ht => exp_len ht) hη
  rw [show ∫ w, binLen 0 w ∂gapLaw = 2 * Real.exp (-(1 / 2)) from integral_len.2] at h
  exact h

/-- The number of bins with `k` observations among `N` greedy bins. -/
theorem size_dev {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) : ∃ q ∈ Ioo (0 : ℝ) 1, ∀ N : ℕ,
    gapLaw.real {w | ¬|(∑ i ∈ Finset.range N, if binSize i w = k then (1 : ℝ) else 0) -
      N * sparse k| ≤ N * η} ≤ 2 * q ^ N := by
  have hm : Measurable fun p : ℕ × ℝ => if p.1 = k then (1 : ℝ) else 0 :=
    (measurable_of_countable fun i : ℕ => if i = k then (1 : ℝ) else 0).comp measurable_fst
  have h := iid_dev (X := fun i w => if binSize i w = k then (1 : ℝ) else 0)
    (fun i => hm.comp ((measurable_binSize i).prodMk (measurable_binLen i)))
    (iIndepFun_bins.comp (fun _ p => if p.1 = k then (1 : ℝ) else 0) fun _ => hm)
    (fun i => (identDistrib_bins i).comp hm) one_pos (fun t _ => ?_) hη
  · rw [show ∫ w, (if binSize 0 w = k then (1 : ℝ) else 0) ∂gapLaw = sparse k from
      (integral_indicator_size hk).2] at h
    exact h
  · refine Integrable.of_bound (C := Real.exp |t|)
      ((hm.comp ((measurable_binSize 0).prodMk (measurable_binLen 0))).const_mul
        t).exp.aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    split_ifs
    · rw [mul_one]; exact le_abs_self t
    · rw [mul_zero]; exact abs_nonneg t

/-- **From sums to counts**, for one sequence of gaps. -/
theorem count_near {m η s T : ℝ} {k : ℕ} {w : ℕ → ℝ} (hm : 1 ≤ m) (hη : 0 < η) (hη1 : η ≤ m⁻¹)
    (hT : 1 / η ≤ T) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : |cut ⌊(m⁻¹ - η) * T⌋₊ w - ⌊(m⁻¹ - η) * T⌋₊ * m| ≤
      ⌊(m⁻¹ - η) * T⌋₊ * (η * m / (2 * (m⁻¹ + η))))
    (h2 : |cut (⌊(m⁻¹ + η) * T⌋₊ + 1) w - (⌊(m⁻¹ + η) * T⌋₊ + 1 : ℕ) * m| ≤
      (⌊(m⁻¹ + η) * T⌋₊ + 1 : ℕ) * (η * m / (2 * (m⁻¹ + η))))
    (h3 : |(∑ i ∈ Finset.range ⌊(m⁻¹ - η) * T⌋₊, if binSize i w = k then (1 : ℝ) else 0) -
      ⌊(m⁻¹ - η) * T⌋₊ * s| ≤ ⌊(m⁻¹ - η) * T⌋₊ * η)
    (h4 : |(∑ i ∈ Finset.range (⌊(m⁻¹ + η) * T⌋₊ + 1), if binSize i w = k then (1 : ℝ) else 0) -
      (⌊(m⁻¹ + η) * T⌋₊ + 1 : ℕ) * s| ≤ (⌊(m⁻¹ + η) * T⌋₊ + 1 : ℕ) * η) :
    |(number T w : ℝ) / T - m⁻¹| ≤ 6 * η ∧ |(numberOf k T w : ℝ) / T - m⁻¹ * s| ≤ 6 * η := by
  have hm0 : 0 < m := by linarith
  set γ := m⁻¹ with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 := inv_le_one_of_one_le₀ hm
  have hγm : γ * m = 1 := inv_mul_cancel₀ hm0.ne'
  have hT0 : 0 < T := (by positivity : 0 < 1 / η).trans_le hT
  have hT1 : 1 ≤ η * T := (div_le_iff₀' hη).1 hT
  set ζ := η * m / (2 * (γ + η)) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hζ1 : (γ + η) * ζ = η * m / 2 := by rw [hζ]; field_simp
  set M := ⌊(γ - η) * T⌋₊
  set N := ⌊(γ + η) * T⌋₊ + 1 with hN
  have hM : (M : ℝ) ≤ (γ - η) * T := Nat.floor_le (mul_nonneg (by linarith) hT0.le)
  have hM' : (γ - η) * T - 1 < M := Nat.sub_one_lt_floor _
  have hN1 : (N : ℝ) ≤ (γ + η) * T + 1 := by
    rw [hN]; push_cast; linarith [Nat.floor_le (show 0 ≤ (γ + η) * T by positivity)]
  have hN' : (γ + η) * T < N := by rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  -- the number of bins
  have c1 : cut M w ≤ T := by
    have a1 := (abs_le.1 h1).2
    have a2 : (M : ℝ) * (m + ζ) ≤ (γ - η) * T * (m + ζ) := by gcongr
    have a3 : (γ - η) * (m + ζ) ≤ 1 := by nlinarith [mul_pos hη hζ0, mul_pos hη hm0]
    nlinarith
  have c2 : T < cut N w := by
    have a1 := (abs_le.1 h2).1
    have a0 : ζ ≤ m / 2 := by
      rw [hζ, div_le_iff₀ (by positivity)]; nlinarith [mul_pos hγ0 hm0]
    have a2 : (γ + η) * T * (m - ζ) ≤ N * (m - ζ) := by gcongr; linarith
    have a3 : 1 < (γ + η) * (m - ζ) := by nlinarith [mul_pos hη hm0]
    nlinarith
  have d1 : M ≤ number T w := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · omega
    · have : M - 1 < number T w := lt_number.2 (by rwa [Nat.sub_add_cancel h0])
      omega
  have d2 : number T w ≤ N := by
    by_contra h0
    exact (lt_number.1 (not_le.1 h0)).not_gt (c2.trans (cut_strictMono w (Nat.lt_succ_self N)))
  have d1' : (M : ℝ) ≤ number T w := by exact_mod_cast d1
  have d2' : (number T w : ℝ) ≤ N := by exact_mod_cast d2
  have e1 : (∑ i ∈ Finset.range M, if binSize i w = k then (1 : ℝ) else 0) ≤ numberOf k T w := by
    rw [numberOf_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono d1) fun _ _ _ => by positivity
  have e2 : (numberOf k T w : ℝ) ≤ ∑ i ∈ Finset.range N, if binSize i w = k then (1 : ℝ) else 0 := by
    rw [numberOf_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono d2) fun _ _ _ => by positivity
  have key {a b : ℝ} (hl : (b - 6 * η) * T ≤ a) (hu : a ≤ (b + 6 * η) * T) :
      |a / T - b| ≤ 6 * η := by
    rw [abs_le]
    constructor
    · linarith [(le_div_iff₀ hT0).2 hl]
    · linarith [(div_le_iff₀ hT0).2 hu]
  refine ⟨key (by nlinarith) (by nlinarith), key ?_ ?_⟩
  · have a1 := (abs_le.1 h3).1
    have a2 : ((γ - η) * T - 1) * s ≤ M * s := by gcongr
    have a3 : (M : ℝ) * η ≤ 1 * T * η := by
      gcongr; exact hM.trans (by gcongr; linarith)
    have a4 : η * T * s ≤ η * T * 1 := by gcongr
    nlinarith
  · have a1 := (abs_le.1 h4).2
    have a2 : (N : ℝ) * s ≤ ((γ + η) * T + 1) * s := by gcongr
    have a3 : (N : ℝ) * η ≤ ((1 + 1) * T + 1) * η := by
      gcongr; exact hN1.trans (by gcongr; linarith)
    have a4 : η * T * s ≤ η * T * 1 := by gcongr
    have a5 : η ≤ 1 := hη1.trans hγ1
    nlinarith

/-- **The greedy bins follow the law of large numbers**, off an event with small probability. -/
theorem typical_rare {ε : ℝ} (hε : 0 < ε) (K₀ : ℕ) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop,
    gapLaw {w | ¬Typical ε K₀ T (points w ∩ Ioc 0 T)} ≤ ENNReal.ofReal (C * Real.exp (-(c * T))) := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, K = K₀ + 1 := ⟨_, rfl⟩
  set m := 2 * Real.exp (-(1 / 2)) with hmd
  have hm : 1 ≤ m := by
    have h1 : Real.exp (1 / 2) ≤ 2 := by
      have := rho_lt_one; unfold rho at this; linarith
    rw [hmd, Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]; exact h1
  have hm0 : 0 < m := by linarith
  have hmi : m⁻¹ = √(Real.exp 1) / 2 := inv_mean
  have hγ0 : 0 < m⁻¹ := by positivity
  set η := min (ε / 6) (m⁻¹ / 2)
  have hη : 0 < η := by positivity
  have hη1 : η ≤ m⁻¹ / 2 := min_le_right _ _
  have hη2 : 6 * η ≤ ε := by linarith [min_le_left (ε / 6) (m⁻¹ / 2)]
  set ζ := η * m / (2 * (m⁻¹ + η))
  have hζ : 0 < ζ := by positivity
  obtain ⟨q, hq, h1⟩ := cut_dev hζ
  have h2 := fun k : ℕ => size_dev (k := k + 1) (by omega) hη
  choose Q hQ h2 using h2
  -- one rate for all
  obtain ⟨p, hp, hqp, hQp⟩ : ∃ p ∈ Ioo (0 : ℝ) 1, q ≤ p ∧ ∀ k ∈ Finset.range K, Q k ≤ p := by
    have : ∀ L : ℕ, ∃ p ∈ Ioo (0 : ℝ) 1, q ≤ p ∧ ∀ k ∈ Finset.range L, Q k ≤ p := fun L => by
      induction L with
      | zero => exact ⟨q, hq, le_rfl, by simp⟩
      | succ L ih =>
        obtain ⟨p, hp, h3, h4⟩ := ih
        refine ⟨max p (Q L), ⟨hp.1.trans_le (le_max_left _ _), max_lt hp.2 (hQ L).2⟩,
          h3.trans (le_max_left _ _), fun k hk => ?_⟩
        rw [Finset.range_add_one, Finset.mem_insert] at hk
        rcases hk with rfl | hk
        · exact le_max_right _ _
        · exact (h4 k hk).trans (le_max_left _ _)
    exact this K
  have hlog : Real.log p < 0 := Real.log_neg hp.1 hp.2
  set c := -Real.log p * (m⁻¹ / 2) with hc
  have hc0 : 0 < c := mul_pos (by linarith) (by positivity)
  refine ⟨(4 * (K + 1)) * Real.exp (-Real.log p), c, by positivity, hc0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 / η)] with T hT
  have hT0 : 0 < T := (by positivity : 0 < 1 / η).trans_le hT
  set M := ⌊(m⁻¹ - η) * T⌋₊
  set N := ⌊(m⁻¹ + η) * T⌋₊ + 1
  have hMN : M ≤ N := (Nat.floor_le_floor (by gcongr; linarith)).trans (Nat.le_succ _)
  have hpow : p ^ M ≤ Real.exp (-Real.log p) * Real.exp (-(c * T)) := by
    have hM' : (m⁻¹ - η) * T - 1 < M := Nat.sub_one_lt_floor _
    have h3 : m⁻¹ / 2 * T - 1 ≤ M := by nlinarith
    rw [← Real.exp_log (pow_pos hp.1 M), Real.log_pow, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [hc]; nlinarith
  have hsmall {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (h : r ≤ p) {L : ℕ} (hL : M ≤ L) :
      2 * r ^ L ≤ 2 * (Real.exp (-Real.log p) * Real.exp (-(c * T))) := by
    have : r ^ L ≤ p ^ M := (pow_le_pow_left₀ hr.1.le h L).trans
      (pow_le_pow_of_le_one hp.1.le hp.2.le hL)
    linarith [this.trans hpow]
  set δ := Real.exp (-Real.log p) * Real.exp (-(c * T))
  let E (L : ℕ) : Set (ℕ → ℝ) := {w | ¬|cut L w - L * m| ≤ L * ζ}
  let G (L k : ℕ) : Set (ℕ → ℝ) := {w | ¬|(∑ i ∈ Finset.range L,
    if binSize i w = k + 1 then (1 : ℝ) else 0) - L * sparse (k + 1)| ≤ L * η}
  have hE : ∀ L, M ≤ L → gapLaw.real (E L) ≤ 2 * δ := fun L hL => (h1 L).trans (hsmall hq hqp hL)
  have hG : ∀ L, M ≤ L → ∀ k ∈ Finset.range K, gapLaw.real (G L k) ≤ 2 * δ := fun L hL k hk =>
    (h2 k L).trans (hsmall (hQ k) (hQp k hk) hL)
  let B : Set (ℕ → ℝ) := (E M ∪ E N) ∪ ⋃ k ∈ Finset.range K, (G M k ∪ G N k)
  have hB : gapLaw.real B ≤ 4 * (K + 1) * δ := by
    have h3 : gapLaw.real (⋃ k ∈ Finset.range K, (G M k ∪ G N k)) ≤ K * (4 * δ) := by
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k hk =>
        (measureReal_union_le _ _).trans (add_le_add (hG M le_rfl k hk) (hG N hMN k hk))).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have h4 := (measureReal_union_le (μ := gapLaw) (E M) (E N)).trans
      (add_le_add (hE M le_rfl) (hE N hMN))
    refine (measureReal_union_le _ _).trans ((add_le_add h4 h3).trans_eq (by ring))
  have hs1 : ∀ k, sparse (k + 1) ≤ 1 := fun k =>
    (hasSum_sparse.summable.le_tsum k fun j _ => sparse_nonneg _).trans_eq hasSum_sparse.tsum_eq
  have hsub : {w | ¬Typical ε K₀ T (points w ∩ Ioc 0 T)} ≤ᵐ[gapLaw] B := by
    filter_upwards [ae_good] with w hw h3
    by_contra h4
    have h4 : w ∉ B := h4
    simp only [B, E, G, mem_union, mem_iUnion, not_or, mem_ofPred_eq, not_not, not_exists] at h4
    obtain ⟨⟨a1, a2⟩, a3⟩ := h4
    refine h3 ⟨binList w (number T w), (hw.upto hT0.le).congr ?_, ?_, fun k hk1 hk2 => ?_⟩
    · rw [inter_assoc, inter_self]
    · rw [length_binList, ← hmi]
      have h0 : 0 ∈ Finset.range K := Finset.mem_range.2 (by omega)
      exact ((count_near (k := 0 + 1) hm hη (by linarith) hT (sparse_nonneg _) (hs1 0) a1 a2
        (a3 0 h0).1 (a3 0 h0).2).1).trans hη2
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : j ∈ Finset.range K := Finset.mem_range.2 (by omega)
      rw [sizeCount_binList, ← hmi]
      exact ((count_near hm hη (by linarith) hT (sparse_nonneg _) (hs1 j) a1 a2
        (a3 j hj).1 (a3 j hj).2).2).trans hη2
  have h5 := measure_mono_ae hsub
  refine h5.trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hB.trans_eq (by simp only [δ]; ring))

end TameBins.Sure
