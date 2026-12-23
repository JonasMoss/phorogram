module

public import SharpCount.RegionFamily
public import H1Counts.Public
public import H1Counts.Localize
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # The choice of regions (section 2.3)

First choose finitely many closed intervals on which f is positive and that miss a small part of
{f > 0}. Then cut them into pieces on which f' is close to one number each. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {f g : ℝ → ℝ} {s : Finset (ℝ × ℝ)}

/-- The points of [0,1] where f is positive. -/
def posSet (f : ℝ → ℝ) : Set ℝ := {x ∈ Icc 0 1 | 0 < f x}

/-- Step 1. The members are strictly apart, f is at least lo on them, and little of {f > 0} is
missing. -/
theorem exists_thin_cover (h : H1Density f) {θ : ℝ} (hθ : 0 < θ) : ∃ (s : Finset (ℝ × ℝ)) (lo : ℝ),
    0 < lo ∧ Family s ∧ (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) ∧
    (∀ x ∈ cover s, lo ≤ f x) ∧ volume.real (posSet f \ cover s) ≤ θ := by
  classical
  have hc := h.dens.cont
  let O : Set ℝ := Ioo 0 1 ∩ {x | 0 < ext f x}
  have hO : IsOpen O := isOpen_Ioo.inter (isOpen_lt continuous_const hc)
  have hOf : volume O ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (by simp)
  obtain ⟨C, hCO, hC, hCm⟩ := hO.measurableSet.exists_isCompact_sdiff_lt hOf
    (ENNReal.ofReal_pos.mpr (half_pos hθ)).ne'
  obtain ⟨δ, hδ, hth⟩ := hC.exists_thickening_subset_open hO hCO
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (1/δ) (2/θ)))
  have hN1 : (1:ℝ) < N := (le_max_left _ _).trans_lt hN
  have hN0 : (0:ℝ) < N := by linarith
  have hNδ : 1/(N:ℝ) < δ := by
    rw [div_lt_comm₀ hN0 hδ]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have hNθ : 1/(N:ℝ) ≤ θ/2 := by
    rw [div_le_iff₀ hN0]
    have := ((le_max_right (1/δ) (2/θ)).trans (le_max_right _ _)).trans hN.le
    rw [div_le_iff₀ hθ] at this
    linarith
  -- the cells of mesh 1/N that meet C, a little shortened
  let w : ℝ := 1/N - 1/(N:ℝ)^2
  have hw : 0 < w := by
    unfold w
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hN0]; nlinarith
  have hw1 : w < 1/N := by unfold w; linarith [show 0 < 1/(N:ℝ)^2 by positivity]
  let J := (Finset.range N).filter fun j : ℕ =>
    (Icc ((j:ℝ)/N) ((j:ℝ)/N+1/N) ∩ C).Nonempty
  let I (j : ℕ) : ℝ × ℝ := ((j:ℝ)/N, (j:ℝ)/N + w)
  let s := J.image I
  have hJ {j : ℕ} (hj : j ∈ J) : Icc ((j:ℝ)/N) ((j:ℝ)/N+1/N) ⊆ O := by
    obtain ⟨z, hz, hzC⟩ := (Finset.mem_filter.mp hj).2
    intro x hx
    refine hth (Metric.mem_thickening_iff.mpr ⟨z, hzC, ?_⟩)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hz.1, hz.2]
  have hstep {i j : ℕ} (hij : i < j) : (i:ℝ)/N + w < (j:ℝ)/N := by
    have : ((i:ℝ)+1)/N ≤ (j:ℝ)/N := by gcongr; exact_mod_cast hij
    rw [add_div] at this; linarith
  have hsO : cover s ⊆ O := by
    intro x hx
    obtain ⟨p, hp, h1⟩ := mem_cover.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact hJ hj ⟨h1.1, h1.2.trans (by simp only [I]; linarith)⟩
  have hsep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 < q.1 ∨ q.2 < p.1 := by
    intro p hp q hq hpq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    rcases lt_trichotomy i j with h1 | rfl | h1
    · exact .inl (hstep h1)
    · exact (hpq rfl).elim
    · exact .inr (hstep h1)
  obtain ⟨lo, hlo, hlof⟩ := (cover_compact s).exists_forall_le' hc.continuousOn (a := 0)
    fun x hx => (hsO hx).2
  refine ⟨s, lo, hlo, ⟨fun p hp => ?_, fun p hp q hq hpq => (hsep p hp q hq hpq).imp le_of_lt
    le_of_lt⟩, hsep, fun x hx => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨by positivity, by simp only [I]; linarith, ?_⟩
    exact (hJ hj (show (j:ℝ)/N + w ∈ Icc _ _ from ⟨by linarith, by linarith⟩)).1.2.le
  · have := hlof x hx
    rwa [ext_eq (Ioo_subset_Icc_self (hsO hx).1)] at this
  · -- the missing part: two points, the part of O outside C, and the short gaps
    have hsub : posSet f \ cover s ⊆ ({0, 1} : Set ℝ) ∪ ((O \ C) ∪
        ⋃ j ∈ Finset.range N, Icc ((j:ℝ)/N + w) ((j:ℝ)/N + 1/N)) := by
      rintro x ⟨⟨hx, hfx⟩, hxs⟩
      by_cases h0 : x = 0 ∨ x = 1
      · exact .inl h0
      · push Not at h0
        have hxO : x ∈ O := ⟨⟨hx.1.lt_of_ne h0.1.symm, hx.2.lt_of_ne h0.2⟩, by
          change 0 < ext f x; rwa [ext_eq hx]⟩
        refine .inr ?_
        by_cases hxC : x ∈ C
        · refine .inr ?_
          obtain ⟨j, hj, h1⟩ := icc_cells (w := 1/N) 0 (M := N) (by exact_mod_cast hN0) (x := x)
            (by rw [mul_one_div_cancel hN0.ne', zero_add]; exact hx)
          rw [zero_add, mul_one_div] at h1
          refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ?_, h1.2⟩
          refine le_of_not_gt fun h2 => hxs (mem_cover.mpr ⟨I j, ?_, h1.1, h2.le⟩)
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hj, x, h1, hxC⟩)
        · exact .inl ⟨hxO, hxC⟩
    have h1 : volume (posSet f \ cover s) ≤ ENNReal.ofReal θ := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [(Set.toFinite ({0, 1} : Set ℝ)).measure_zero, zero_add]
      refine (measure_union_le _ _).trans ?_
      have h2 : volume (⋃ j ∈ Finset.range N, Icc ((j:ℝ)/N + w) ((j:ℝ)/N + 1/N)) ≤
          ENNReal.ofReal (θ/2) := by
        refine (measure_biUnion_finset_le _ _).trans ?_
        have h3 (j : ℕ) : (j:ℝ)/N + 1/N - ((j:ℝ)/N + w) = 1/(N:ℝ)^2 := by unfold w; ring
        simp only [Real.volume_Icc, h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ hNθ)
        field_simp
      calc _ ≤ ENNReal.ofReal (θ/2) + ENNReal.ofReal (θ/2) := add_le_add hCm.le h2
        _ = _ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
    exact ENNReal.toReal_le_of_le_ofReal hθ.le h1

/-- Step 2, for any integrable function: cut the family so that g is close to constants. -/
theorem exists_pieces (hs : Family s) (hg : Integrable g) {ς : ℝ} (hς : 0 < ς) :
    ∃ (I : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ), Family I ∧ cover I = cover s ∧
      (∀ p ∈ I, ∃ q ∈ s, Icc p.1 p.2 ⊆ Icc q.1 q.2) ∧
      ∑ p ∈ I, ∫ x in p.1..p.2, |g x - a p| ≤ ς := by
  classical
  obtain ⟨φ, hφs, hφ, hφc, hφi⟩ := hg.exists_hasCompactSupport_integral_sub_le (half_pos hς)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp (hφs.uniformContinuous_of_continuous hφc)
    (ς/2) (half_pos hς)
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (1/δ))
  have hM0 : (0:ℝ) < M := (le_max_left _ _).trans_lt hM
  have hMδ : 1/(M:ℝ) < δ := by
    rw [div_lt_comm₀ hM0 hδ]; exact (le_max_right _ _).trans_lt hM
  let w (q : ℝ × ℝ) : ℝ := (q.2 - q.1)/M
  let c (z : (ℝ × ℝ) × ℕ) : ℝ × ℝ := (z.1.1 + z.2*w z.1, z.1.1 + z.2*w z.1 + w z.1)
  let I := (s ×ˢ Finset.range M).image c
  have hw {q} (hq : q ∈ s) : 0 < w q := div_pos (sub_pos.mpr (hs.mem q hq).2.1) hM0
  have hMw (q) : q.1 + M*w q = q.2 := by unfold w; field_simp; ring
  have hin {q} (hq : q ∈ s) {j : ℕ} (hj : j < M) :
      q.1 ≤ (c (q, j)).1 ∧ (c (q, j)).2 ≤ q.2 := by
    have h1 := hw hq
    have h2 : (j:ℝ) + 1 ≤ M := by exact_mod_cast hj
    refine ⟨by simp only [c]; nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)], ?_⟩
    rw [← hMw q]; simp only [c]; nlinarith
  have hstep {q} (hq : q ∈ s) {i j : ℕ} (hij : i < j) : (c (q, i)).2 ≤ (c (q, j)).1 := by
    have h1 := hw hq
    have h2 : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
    simp only [c]; nlinarith
  have hI : Family I := by
    constructor
    · intro p hp
      obtain ⟨⟨q, j⟩, hz, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hq, hj⟩ := Finset.mem_product.mp hz
      have h1 := hin hq (Finset.mem_range.mp hj)
      have h2 := hs.mem q hq
      exact ⟨h2.1.trans h1.1, by simp only [c]; linarith [hw hq], h1.2.trans h2.2.2⟩
    · intro p hp p' hp' hne
      obtain ⟨⟨q, j⟩, hz, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨q', j'⟩, hz', rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨hq, hj⟩ := Finset.mem_product.mp hz
      obtain ⟨hq', hj'⟩ := Finset.mem_product.mp hz'
      by_cases hqq : q = q'
      · subst hqq
        rcases lt_trichotomy j j' with h1 | rfl | h1
        · exact .inl (hstep hq h1)
        · exact (hne rfl).elim
        · exact .inr (hstep hq h1)
      · have h1 := hin hq (Finset.mem_range.mp hj)
        have h2 := hin hq' (Finset.mem_range.mp hj')
        rcases hs.sep q hq q' hq' hqq with h3 | h3
        · exact .inl (h1.2.trans (h3.trans h2.1))
        · exact .inr (h2.2.trans (h3.trans h1.1))
  refine ⟨I, fun p => φ p.1, hI, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨p, hp, h1⟩ := mem_cover.mp hx
      obtain ⟨⟨q, j⟩, hz, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hq, hj⟩ := Finset.mem_product.mp hz
      have h2 := hin hq (Finset.mem_range.mp hj)
      exact mem_cover.mpr ⟨q, hq, h2.1.trans h1.1, h1.2.trans h2.2⟩
    · intro hx
      obtain ⟨q, hq, h1⟩ := mem_cover.mp hx
      obtain ⟨j, hj, h2⟩ := icc_cells (w := w q) q.1 (M := M) (by exact_mod_cast hM0)
        (by rw [hMw]; exact h1)
      exact mem_cover.mpr ⟨c (q, j), Finset.mem_image_of_mem _
        (Finset.mem_product.mpr ⟨hq, Finset.mem_range.mpr hj⟩), h2⟩
  · intro p hp
    obtain ⟨⟨q, j⟩, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq, hj⟩ := Finset.mem_product.mp hz
    have h2 := hin hq (Finset.mem_range.mp hj)
    exact ⟨q, hq, Icc_subset_Icc h2.1 h2.2⟩
  · have hdi : Integrable fun x => |g x - φ x| := (hg.sub hφi).abs
    have h1 (p) (hp : p ∈ I) : (∫ x in p.1..p.2, |g x - φ p.1|) ≤
        (∫ x in p.1..p.2, |g x - φ x|) + ς/2*(p.2 - p.1) := by
      obtain ⟨⟨q, j⟩, hz, hpe⟩ := Finset.mem_image.mp hp
      obtain ⟨hq, hj⟩ := Finset.mem_product.mp hz
      have hlen : p.2 - p.1 < δ := by
        have h2 := hs.mem q hq
        have h3 : w q ≤ 1/M := by
          unfold w; exact div_le_div_of_nonneg_right (by linarith) hM0.le
        rw [← hpe]; simp only [c]; linarith
      have hle := (hI.mem p hp).2.1.le
      have h4 : (∫ x in p.1..p.2, |g x - φ p.1|) ≤ ∫ x in p.1..p.2, (|g x - φ x| + ς/2) := by
        refine intervalIntegral.integral_mono_on hle
          (hg.intervalIntegrable.sub intervalIntegrable_const).abs
          (hdi.intervalIntegrable.add intervalIntegrable_const) fun x hx => ?_
        have h5 := hu (a := x) (b := p.1) (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
        rw [Real.dist_eq] at h5
        linarith [abs_sub_le (g x) (φ x) (φ p.1)]
      rw [intervalIntegral.integral_add hdi.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul] at h4
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 := hI.sum_integral hdi.integrableOn fun x => abs_nonneg _
    have h3 : (∫ x in cover I, |g x - φ x|) ≤ ∫ x, |g x - φ x| :=
      setIntegral_le_integral hdi (ae_of_all _ fun x => abs_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left hI.sum_length (half_pos hς).le
    simp only [Real.norm_eq_abs] at hφ
    linarith

/-- The derivative, extended by zero. -/
def slope₀ (f : ℝ → ℝ) : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (deriv f)

theorem slope_integrable (h : H1Density f) : Integrable (slope₀ f) := by
  have h1 : IntegrableOn (slope₀ f) (Ioc 0 1) := (h.dens.int 0 1).1
  have h2 := h1.integrable_indicator measurableSet_Ioc
  rwa [show (Ioc (0:ℝ) 1).indicator (slope₀ f) = slope₀ f by
    unfold slope₀; rw [indicator_indicator, inter_self]] at h2

theorem slope_dev {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (a : ℝ) :
    ∫ x in l..r, |slope₀ f x - a| = ∫ x in l..r, |deriv f x - a| := by
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le hlr] at hx
  rw [slope₀, indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hl.trans_lt hx.1, hx.2.trans hr⟩)]

/-- **The regions of section 2.3.** The union K = cover s and the bound lo are chosen first, from θ.
Then for every ς the set K is cut into intervals p with numbers a p. -/
theorem exists_regions (h : H1Density f) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (s : Finset (ℝ × ℝ)) (lo : ℝ), 0 < lo ∧ Family s ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) ∧ (∀ x ∈ cover s, lo ≤ f x) ∧
      volume.real (posSet f \ cover s) ≤ θ ∧
      ∀ ς : ℝ, 0 < ς → ∃ (I : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ), Family I ∧ cover I = cover s ∧
        (∀ p ∈ I, ∃ q ∈ s, Icc p.1 p.2 ⊆ Icc q.1 q.2) ∧
        ∑ p ∈ I, ∫ x in p.1..p.2, |deriv f x - a p| ≤ ς := by
  obtain ⟨s, lo, hlo, hs, hsep, hf, hθ'⟩ := exists_thin_cover h hθ
  refine ⟨s, lo, hlo, hs, hsep, hf, hθ', fun ς hς => ?_⟩
  obtain ⟨I, a, hI, hc, hq, hle⟩ := exists_pieces hs (slope_integrable h) hς
  refine ⟨I, a, hI, hc, hq, le_of_eq_of_le (Finset.sum_congr rfl fun p hp => ?_) hle⟩
  have := hI.mem p hp
  exact (slope_dev this.1 this.2.1.le this.2.2 _).symm

open Classical in
/-- The calm sets of the good intervals, with their total measure. -/
theorem regions_calm (h : H1Density f) {I : Finset (ℝ × ℝ)} (hI : Family I) {a : ℝ × ℝ → ℝ}
    {ς c : ℝ} (hle : ∑ p ∈ I, ∫ x in p.1..p.2, |deriv f x - a p| ≤ ς) (hc : 0 < c) :
    ∃ O : ℝ × ℝ → Set ℝ, (∀ p ∈ I, c ≤ |a p| →
        MeasurableSet (O p) ∧ Calm (deriv f) (a p) p.1 p.2 (O p)) ∧
      ∑ p ∈ I.filter (fun p => c ≤ |a p|), volume (O p) ≤ ENNReal.ofReal (32*ς/c) := by
  have key (p) (hp : p ∈ I ∧ c ≤ |a p|) : ∃ O, MeasurableSet O ∧
      Calm (deriv f) (a p) p.1 p.2 O ∧
      volume O ≤ ENNReal.ofReal (32/c * ∫ x in p.1..p.2, |deriv f x - a p|) := by
    obtain ⟨h0, h1, h2⟩ := hI.mem p hp.1
    have ha : 0 < |a p| := hc.trans_le hp.2
    obtain ⟨O, hO, hcalm, hv⟩ := h.dens.exists_calm (abs_pos.mp ha) h1.le
    refine ⟨O, hO, fun y hy l r hl hly hyr hr => ?_, hv.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · have := hcalm y hy l r hl hly hyr hr
      rwa [← slope_dev (h0.trans hl) (hly.trans hyr) (hr.trans h2)]
    · have := slope_dev (f := f) h0 h1.le h2 (a p)
      unfold slope₀ at this
      rw [this]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hc hp.2) ?_
      exact intervalIntegral.integral_nonneg h1.le fun _ _ => abs_nonneg _
  choose! O hO using key
  refine ⟨O, fun p hp hpa => ⟨(hO p ⟨hp, hpa⟩).1, (hO p ⟨hp, hpa⟩).2.1⟩, ?_⟩
  have h0 (p) (hp : p ∈ I) : 0 ≤ 32/c * ∫ x in p.1..p.2, |deriv f x - a p| :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (hI.mem p hp).2.1.le fun _ _ => abs_nonneg _)
  refine (Finset.sum_le_sum fun p hp => (hO p (Finset.mem_filter.mp hp)).2.2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun p hp => h0 p (Finset.mem_filter.mp hp).1]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p hp _ => h0 p hp).trans ?_
  rw [← Finset.mul_sum, mul_div_right_comm]
  gcongr

end OracleCount.SharpCount
