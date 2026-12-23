module

public import CountClt.PointsLaw
public import Count.TubeProb
public import Mathlib.Tactic

/-! # The start of the path

A Poisson sample of mean size q on (0,1], with the count N(u) of the points up to u. The path starts
at a further point. With probability of order q^(-1/2) the path stays above a line of a somewhat
larger rate κ, and it ends higher by at least √q (`near_high`). The same holds on the lower side
without the further point (`near_low`). Both follow from the ballot lemmas, given the number of
points. The oscillation is at most of order √q on the event. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-! ### One-sided limits of counts -/

theorem count_congr {S S' : Set ℝ} {w : Batch} (h : ∀ i, w.2 i ∈ S ↔ w.2 i ∈ S') :
    countIn S w = countIn S' w := by
  classical
  unfold countIn
  exact Finset.sum_congr rfl fun i _ => if_congr (h i) rfl rfl

/-- Counts up to t converge to the count before v if t increases to v. -/
theorem count_left (w : Batch) (v : ℝ) :
    ∀ᶠ t in 𝓝[<] v, countIn (Iic t) w = countIn (Iio v) w := by
  have h : ∀ i, ∀ᶠ t in 𝓝[<] v, (w.2 i ≤ t ↔ w.2 i < v) := fun i => by
    rcases lt_or_ge (w.2 i) v with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with t ht
      exact iff_of_true (le_of_lt ht) h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact iff_of_false (fun h' => (h.trans h').not_gt ht) h.not_gt
  filter_upwards [eventually_all.mpr h] with t ht
  exact count_congr ht

/-- Counts before v converge to the count up to u if v decreases to u. -/
theorem count_right (w : Batch) (u : ℝ) :
    ∀ᶠ v in 𝓝[>] u, countIn (Iio v) w = countIn (Iic u) w ∧
      countIn (Iic v) w = countIn (Iic u) w := by
  have h : ∀ i, ∀ᶠ v in 𝓝[>] u, (w.2 i < v ↔ w.2 i ≤ u) ∧ (w.2 i ≤ v ↔ w.2 i ≤ u) := fun i => by
    rcases le_or_gt (w.2 i) u with h | h
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact ⟨iff_of_true (h.trans_lt hv) h, iff_of_true (h.trans (le_of_lt hv)) h⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with v hv
      exact ⟨iff_of_false (lt_asymm hv) h.not_ge, iff_of_false (not_le.mpr hv) h.not_ge⟩
  filter_upwards [eventually_all.mpr h] with t ht
  exact ⟨count_congr fun i => (ht i).1, count_congr fun i => (ht i).2⟩

/-- A bound between continuous functions holds everywhere if it holds at b and at all rational
points. -/
theorem band_dense {N : ℝ → ℕ} {lo hi : ℝ → ℝ} {a b : ℝ} (hlo : Continuous lo) (hhi : Continuous hi)
    (hN : ∀ t ∈ Ico a b, ∀ᶠ t' in 𝓝[>] t, N t' = N t)
    (h : ∀ t ∈ Icc a b, (t = b ∨ t ∈ range ((↑) : ℚ → ℝ)) → lo t ≤ N t ∧ N t ≤ hi t) :
    ∀ t ∈ Icc a b, lo t ≤ N t ∧ N t ≤ hi t := by
  intro t ht
  rcases ht.2.eq_or_lt with hb | hb
  · exact h t ht (.inl hb)
  have h1 : ∃ᶠ t' in 𝓝[>] t, t' ∈ range ((↑) : ℚ → ℝ) := by
    refine (frequently_nhdsWithin_iff.mpr ?_)
    refine frequently_iff.mpr fun {U} hU => ?_
    obtain ⟨e, he, hs⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + e by linarith)
    exact ⟨q, hs (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith),
      ⟨q, rfl⟩, hq1⟩
  have h2 : ∀ᶠ t' in 𝓝[>] t, t' ∈ Ioo t b := Ioo_mem_nhdsGT hb
  have h3 : ∃ᶠ t' in 𝓝[>] t, lo t' ≤ N t ∧ N t ≤ hi t' := by
    refine (h1.and_eventually ((hN t ⟨ht.1, hb⟩).and h2)).mono fun t' h' => ?_
    have := h t' ⟨ht.1.trans h'.2.2.1.le, h'.2.2.2.le⟩ (.inr h'.1)
    rwa [h'.2.1] at this
  constructor
  · by_contra! hc
    have h4 : ∀ᶠ t' in 𝓝[>] t, (N t:ℝ) < lo t' :=
      (hlo.tendsto t).mono_left nhdsWithin_le_nhds |>.eventually_const_lt hc
    obtain ⟨t', h5, h6⟩ := (h3.and_eventually h4).exists
    exact h5.1.not_gt h6
  · by_contra! hc
    have h4 : ∀ᶠ t' in 𝓝[>] t, hi t' < N t :=
      (hhi.tendsto t).mono_left nhdsWithin_le_nhds |>.eventually_lt_const hc
    obtain ⟨t', h5, h6⟩ := (h3.and_eventually h4).exists
    exact h5.2.not_gt h6

theorem meas_band {A : Set ℝ} {S : ℝ → Set ℝ} {lo hi : ℝ → ℝ} {a b : ℝ} (hlo : Continuous lo)
    (hhi : Continuous hi) (hS : ∀ t ∈ Icc a b, MeasurableSet (S t) ∧ S t ⊆ A)
    (hN : ∀ w, ∀ t ∈ Ico a b, ∀ᶠ t' in 𝓝[>] t, countIn (S t') w = countIn (S t) w) :
    MeasurableSet[countField A]
      {w | ∀ t ∈ Icc a b, lo t ≤ countIn (S t) w ∧ countIn (S t) w ≤ hi t} := by
  let D : Set ℝ := Icc a b ∩ ({b} ∪ range ((↑) : ℚ → ℝ))
  have hD : D.Countable :=
    ((countable_singleton b).union (countable_range _)).mono inter_subset_right
  have h : {w | ∀ t ∈ Icc a b, lo t ≤ countIn (S t) w ∧ countIn (S t) w ≤ hi t} =
      ⋂ t ∈ D, countIn (S t) ⁻¹' {k : ℕ | lo t ≤ k ∧ k ≤ hi t} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    exact ⟨fun h t ht => h t ht.1, fun h => band_dense hlo hhi (hN w) fun t ht h' => h t ⟨ht, h'⟩⟩
  rw [h]
  let _ : MeasurableSpace Batch := countField A
  exact MeasurableSet.biInter hD fun t ht =>
    countIn_field (hS t ht.1).1 (hS t ht.1).2 (.of_discrete)

theorem ioc_right (a : ℝ) (w : Batch) (t : ℝ) (_ht : a ≤ t) :
    ∀ᶠ t' in 𝓝[>] t, countIn (Ioc a t') w = countIn (Ioc a t) w := by
  have h : ∀ i, ∀ᶠ v in 𝓝[>] t, (w.2 i ≤ v ↔ w.2 i ≤ t) := fun i => by
    rcases le_or_gt (w.2 i) t with h | h
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact iff_of_true (h.trans (le_of_lt hv)) h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with v hv
      exact iff_of_false (not_le.mpr hv) h.not_ge
  filter_upwards [eventually_all.mpr h] with v hv
  exact count_congr fun i => and_congr_right fun _ => hv i

/-! ### The oscillation in the unit window -/

theorem uniform_real {S : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ Ioc 0 1) :
    uniformTime.real S = volume.real S := by
  rw [measureReal_def, uniformTime, Measure.restrict_apply hS, inter_eq_self_of_subset_left h,
    measureReal_def]

theorem uniform_ico : volume.restrict (Ico (0:ℝ) 1) = uniformTime :=
  Measure.restrict_congr_set Ico_ae_eq_Ioc

/-- The window (a, a+b] and the affine map onto it. -/
theorem affine_mean {r q : ℝ≥0} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b ≤ 1)
    (hq : (r:ℝ)*b = q) {S : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ Ioc a (a+b)) :
    r * uniformTime.real S = q * uniformTime.real ((fun u => a + b*u) ⁻¹' S) := by
  have h1 : (fun u => a + b*u) ⁻¹' S ⊆ Ioc 0 1 := fun u hu => by
    obtain ⟨h1, h2⟩ := h hu
    exact ⟨by nlinarith, by nlinarith⟩
  rw [uniform_real hS (h.trans (Ioc_subset_Ioc ha hab)),
    uniform_real (hS.preimage (by fun_prop)) h1,
    show (fun u => a + b*u) ⁻¹' S = (fun u => b*u) ⁻¹' ((fun u => a + u) ⁻¹' S) from rfl,
    measureReal_def, measureReal_def, Real.volume_preimage_mul_left hb.ne', measure_preimage_add,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hb), ← hq]
  field_simp

/-- The path stays within y of its mean. -/
def Flat (q y : ℝ) : Set Batch :=
  {w | ∀ u ∈ Icc (0:ℝ) 1, q*u - y ≤ countIn (Ioc 0 u) w ∧ countIn (Ioc 0 u) w ≤ q*u + y}

theorem flat_meas (q y : ℝ) : MeasurableSet[countField (Ioc 0 1)] (Flat q y) :=
  meas_band (by fun_prop) (by fun_prop)
    (fun _ hu => ⟨measurableSet_Ioc, Ioc_subset_Ioc le_rfl hu.2⟩)
    fun w u hu => ioc_right 0 w u hu.1

theorem flat_prob (q : ℝ≥0) (hq : 0 < q) {x : ℝ} (hx : 0 < x) :
    (poissonSample uniformTime q).real (Flat q (√(2*q*x) + 2*x/3))ᶜ ≤ 2*Real.exp (-x) := by
  let n := ⌈(q:ℝ)⌉₊
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.ceil_pos.mpr (NNReal.coe_pos.mpr hq)
  have hq' : (0:ℝ) < q := hq
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by positivity
  have hn : (n:ℝ) = T^3 := by
    unfold T; rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  let h := q/T^2
  have hh : 0 < h := by unfold h; positivity
  have hhT : h ≤ T := by
    unfold h; rw [div_le_iff₀ (by positivity), show T*T^2 = T^3 by ring, ← hn]; exact Nat.le_ceil _
  obtain ⟨E, hE, hp, hw⟩ := zone_max hT hn le_rfl hh hhT hx
  set y := √(2*q*x) + 2*x/3
  let φ (u : ℝ) := 0 + h/T*u
  have hb : 0 < h/T := by positivity
  have h1 := move_law uniformTime uniformTime (n:ℝ≥0) q (φ := φ) (by fun_prop)
    (A := Ioc 0 (0+h/T)) measurableSet_Ioc
    (fun S hS hs => affine_mean le_rfl hb (by rw [zero_add]; exact (div_le_one hT).mpr hhT)
      (by unfold h; simp only [NNReal.coe_natCast]; rw [hn]; field_simp) hS hs)
    (E := {w | ∀ t ∈ Icc 0 (h/T), n*t - y ≤ countIn (Ioc 0 t) w ∧ countIn (Ioc 0 t) w ≤ n*t + y})
    (meas_band (by fun_prop) (by fun_prop)
      (fun _ hu => ⟨measurableSet_Ioc, Ioc_subset_Ioc le_rfl (by rw [zero_add]; exact hu.2)⟩)
      fun w u hu => ioc_right 0 w u hu.1)
  have h2 : mapBatch φ ⁻¹' {w | ∀ t ∈ Icc 0 (h/T), n*t - y ≤ countIn (Ioc 0 t) w ∧
      countIn (Ioc 0 t) w ≤ n*t + y} = Flat q y := by
    have hc (u : ℝ) (w : Batch) : countIn (Ioc 0 (h/T*u)) (mapBatch φ w) = countIn (Ioc 0 u) w := by
      refine (show countIn (Ioc 0 (h/T*u)) (mapBatch φ w) =
        countIn (φ ⁻¹' Ioc 0 (h/T*u)) w from rfl).trans (count_congr fun i => ?_)
      simp only [φ, mem_preimage, mem_Ioc, zero_add, mul_pos_iff_of_pos_left hb,
        mul_le_mul_iff_right₀ hb]
    have hu (u : ℝ) : (n:ℝ)*(h/T*u) = q*u := by unfold h; rw [hn]; field_simp
    ext w
    constructor
    · intro hw u hu'
      have := hw (h/T*u) ⟨by have := hu'.1; positivity, mul_le_of_le_one_right hb.le hu'.2⟩
      rwa [hc, hu] at this
    · intro hw t ht
      have := hw (t/(h/T)) ⟨by have := ht.1; positivity, (div_le_one hb).mpr ht.2⟩
      rw [← hu, ← hc, mul_div_cancel₀ _ hb.ne'] at this
      exact this
  rw [h2] at h1
  have hm : MeasurableSet (Flat q y) := countField_le _ _ (flat_meas q y)
  have h3 : (poissonSample uniformTime q).real (Flat q y) = (batchLaw n).real
      {w | ∀ t ∈ Icc 0 (h/T), n*t - y ≤ countIn (Ioc 0 t) w ∧ countIn (Ioc 0 t) w ≤ n*t + y} :=
    congrArg ENNReal.toReal h1.symm
  have h4 : E ⊆ {w | ∀ t ∈ Icc 0 (h/T), n*t - y ≤ countIn (Ioc 0 t) w ∧
      countIn (Ioc 0 t) w ≤ n*t + y} := by
    intro w hwE t ht
    have h5 := hw w hwE (T*t) ⟨by have := ht.1; positivity, by
      have := (le_div_iff₀ hT).mp ht.2; linarith⟩
    rw [batchZ_inc hT hn (by have := ht.1; positivity), zone, zero_div,
      mul_div_cancel_left₀ _ hT.ne', sub_zero, sub_zero, abs_div, abs_of_pos hT,
      div_le_iff₀ hT] at h5
    have h6 : (√(2*h*x) + 2*(1/T)*x/3)*T = y := by
      unfold y h
      rw [show 2*(q/T^2)*x = 2*q*x/T^2 by ring, Real.sqrt_div (by positivity), Real.sqrt_sq hT.le]
      field_simp
    rw [h6, show T^2*(T*t) = n*t by rw [hn]; ring] at h5
    have := abs_le.mp h5
    constructor <;> linarith
  have hE' : MeasurableSet E := region_le measurableSet_Ioc _ hE
  rw [measureReal_compl hE', probReal_univ] at hp
  rw [measureReal_compl hm, probReal_univ, h3]
  linarith [measureReal_mono (μ := batchLaw n) h4]

/-! ### Given the number of points -/

variable {k : ℕ} {x : Fin k → ℝ} {q κ y d B : ℝ}

theorem card_countIn (S : Set ℝ) (x : Fin k → ℝ) :
    (Nat.card {i // x i ∈ S} : ℝ) = countIn S ⟨k, x⟩ := by
  classical
  rw [card_eq, countIn]
  push_cast
  exact Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl

theorem countIn_mono {S S' : Set ℝ} (h : S ⊆ S') (w : Batch) : countIn S w ≤ countIn S' w := by
  classical
  unfold countIn
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h1 : w.2 i ∈ S
  · rw [ite_eq_left h1, ite_eq_left (h h1)]
  · rw [ite_eq_right h1]; exact Nat.zero_le _

theorem count_ico (w : Batch) {u v : ℝ} (h : u ≤ v) :
    (countIn (Ico u v) w : ℝ) = countIn (Iio v) w - countIn (Iio u) w := by
  classical
  simp only [countIn, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_Ico, mem_Iio]
  split_ifs <;> norm_num <;> grind

/-- Counts from 0 for a sample in (0,1). -/
theorem count_from (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    countIn (Ioc 0 u) ⟨k, x⟩ = countIn (Iic u) ⟨k, x⟩ ∧
      countIn (Ico 0 u) ⟨k, x⟩ = countIn (Iio u) ⟨k, x⟩ :=
  ⟨count_congr fun i => and_iff_right (hx i).1, count_congr fun i => and_iff_right (hx i).1.le⟩

theorem count_full (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) :
    countIn (Iic 1) ⟨k, x⟩ = k ∧ countIn (Iio 1) ⟨k, x⟩ = k := by
  classical
  constructor
  · unfold countIn
    simp only [mem_Iic]
    rw [Finset.sum_congr rfl fun i _ => ite_eq_left (hx i).2.le]; simp
  · unfold countIn
    simp only [mem_Iio]
    rw [Finset.sum_congr rfl fun i _ => ite_eq_left (hx i).2]; simp

theorem points_inside (k : ℕ) : ∀ᵐ x ∂points k, ∀ i, x i ∈ Ioo (0:ℝ) 1 := by
  refine ae_all_iff.mpr fun i => ?_
  have h : ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) 1), t ∈ Ioo (0:ℝ) 1 := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := (0:ℝ)) (b := 1))]
    exact ae_restrict_mem measurableSet_Ioo
  exact (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin k => volume.restrict (Ico (0:ℝ) 1)) i).ae h

theorem flat_calm (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) (hy : 0 ≤ y) (hκ : |κ - q| ≤ d)
    (h : (⟨k, x⟩ : Batch) ∈ Flat q y) : Calm k κ (2*y+d) x := by
  have h1 (v : ℝ) (h0 : 0 ≤ v) (hv : v ≤ 1) : |(countIn (Iio v) ⟨k, x⟩ : ℝ) - q*v| ≤ y := by
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0, ← (count_from hx 0).2]; simpa [countIn] using hy
    have h2 : ∀ᶠ t in 𝓝[<] v, |(countIn (Iio v) ⟨k, x⟩ : ℝ) - q*t| ≤ y := by
      filter_upwards [count_left ⟨k, x⟩ v, Ioo_mem_nhdsLT h0] with t h3 h4
      rw [← h3, ← (count_from hx t).1, abs_le]
      have := h t ⟨h4.1.le, h4.2.le.trans hv⟩
      constructor <;> linarith
    have h3 : Tendsto (fun t => |(countIn (Iio v) ⟨k, x⟩ : ℝ) - q*t|) (𝓝[<] v)
        (𝓝 |(countIn (Iio v) ⟨k, x⟩ : ℝ) - q*v|) :=
      ((show Continuous fun t => |(countIn (Iio v) ⟨k, x⟩ : ℝ) - q*t| by fun_prop).tendsto
        v).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto h3 h2
  intro u v hu huv hv
  rw [card_countIn, count_ico _ huv]
  have h2 := abs_le.mp (h1 v (hu.trans huv) hv)
  have h3 := abs_le.mp (h1 u hu (huv.trans hv))
  have h4 : |(κ-q)*(v-u)| ≤ d := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans hκ
  have h5 := abs_le.mp h4
  rw [abs_le]
  constructor <;> nlinarith

/-- The path stays above the line of slope κ, and it is high at the end. -/
def High (q κ B : ℝ) : Set Batch :=
  {w | ∀ u ∈ Icc (0:ℝ) 1, κ*u - 1 ≤ countIn (Ioc 0 u) w ∧ countIn (Ioc 0 u) w ≤ q*u + B*√q} ∩
    countIn (Ioc 0 1) ⁻¹' {k : ℕ | κ + √q ≤ k}

/-- The path stays below the line of slope κ, and it is low at the end. -/
def Low (q κ B : ℝ) : Set Batch :=
  {w | ∀ u ∈ Icc (0:ℝ) 1, q*u - B*√q ≤ countIn (Ioc 0 u) w ∧ countIn (Ioc 0 u) w ≤ κ*u} ∩
    countIn (Ioc 0 1) ⁻¹' {k : ℕ | k ≤ κ - √q}

theorem high_meas (q κ B : ℝ) : MeasurableSet[countField (Ioc 0 1)] (High q κ B) :=
  (meas_band (by fun_prop) (by fun_prop)
    (fun _ hu => ⟨measurableSet_Ioc, Ioc_subset_Ioc le_rfl hu.2⟩)
    fun w u hu => ioc_right 0 w u hu.1).inter
    (countIn_field measurableSet_Ioc Subset.rfl .of_discrete)

theorem low_meas (q κ B : ℝ) : MeasurableSet[countField (Ioc 0 1)] (Low q κ B) :=
  (meas_band (by fun_prop) (by fun_prop)
    (fun _ hu => ⟨measurableSet_Ioc, Ioc_subset_Ioc le_rfl hu.2⟩)
    fun w u hu => ioc_right 0 w u hu.1).inter
    (countIn_field measurableSet_Ioc Subset.rfl .of_discrete)

/-- A bound for the counts before v passes to the counts up to u. -/
theorem count_upto (hx : ∀ i, x i ∈ Ioo (0:ℝ) 1) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ v ∈ Icc (0:ℝ) 1, (countIn (Iio v) ⟨k, x⟩ : ℝ) ≤ g v) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (countIn (Iic u) ⟨k, x⟩ : ℝ) ≤ g u := by
  rcases hu.2.eq_or_lt with h1 | h1
  · rw [h1, (count_full hx).1, ← (count_full hx).2]
    exact_mod_cast h 1 ⟨zero_le_one, le_rfl⟩
  refine ge_of_tendsto ((hg.tendsto u).mono_left nhdsWithin_le_nhds : Tendsto g (𝓝[>] u) _) ?_
  filter_upwards [count_right ⟨k, x⟩ u, Ioo_mem_nhdsGT h1] with v h2 h3
  rw [← h2.1]
  exact h v ⟨hu.1.trans h3.1.le, h3.2.le⟩

theorem high_points (hq : 1 ≤ q) (h1 : q ≤ κ) (h2 : κ ≤ q+√q) (hy : 0 ≤ y)
    (hB : 6*y + 4*√q + 1 ≤ B*√q) (h3 : κ+√q ≤ k) (h4 : k ≤ κ+2*√q) :
    1/(5*√q) * (points (k+1)).real {x | (⟨k+1, x⟩ : Batch) ∈ Flat q y} ≤
      (points k).real {x | (⟨k, x⟩ : Batch) ∈ High q κ B} := by
  have hs : 1 ≤ √q := Real.one_le_sqrt.mpr hq
  have hss : √q*√q = q := Real.mul_self_sqrt (by linarith)
  have hκ : 0 < κ := by linarith
  have h5 : 1/(5*√q) ≤ 1 - κ/(k+1) := by
    rw [one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h6 : (points (k+1)).real {x | (⟨k+1, x⟩ : Batch) ∈ Flat q y} ≤
      (points (k+1)).real {x | Calm (k+1) κ (2*y+√q) x} := by
    refine ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_)
    filter_upwards [points_inside (k+1)] with x hx h
    exact flat_calm hx hy (abs_le.mpr ⟨by linarith, by linarith⟩) h
  refine (mul_le_mul h5 h6 measureReal_nonneg (h5.trans' (by positivity))).trans ?_
  refine (ballot_high k hκ).trans ?_
  refine ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_)
  filter_upwards [points_inside k] with x hx ⟨h7, h8⟩
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [(count_from hx u).1]
    have h9 := h8 u hu
    change κ*u ≤ 1 + (Nat.card {i // x i ∈ Iic u} : ℝ) at h9
    rw [card_countIn (Iic u)] at h9
    refine ⟨by linarith, count_upto hx (g := fun u => q*u + B*√q) (by fun_prop) (fun v hv => ?_) hu⟩
    have h10 := (abs_le.mp (h7 0 v le_rfl hv.1 hv.2)).2
    rw [card_countIn, (count_from hx v).2] at h10
    have : (κ-q)*v ≤ √q := (mul_le_of_le_one_right (by linarith) hv.2).trans (by linarith)
    linarith
  · change κ + √q ≤ (countIn (Ioc 0 1) ⟨k, x⟩ : ℝ)
    rw [(count_from hx 1).1, (count_full hx).1]
    exact h3

theorem low_points (hq : 4 ≤ q) (h1 : q-√q ≤ κ) (h2 : κ ≤ q) (hy : 0 ≤ y)
    (hB : 6*y + 4*√q ≤ B*√q) (h4 : k ≤ κ-√q) :
    1/√q * (points k).real {x | (⟨k, x⟩ : Batch) ∈ Flat q y} ≤
      (points k).real {x | (⟨k, x⟩ : Batch) ∈ Low q κ B} := by
  have hs : 2 ≤ √q := Real.le_sqrt_of_sq_le (by linarith)
  have hss : √q*√q = q := Real.mul_self_sqrt (by linarith)
  have hκ : 0 < κ := by nlinarith
  have h5 : 1/√q ≤ 1 - k/κ := by
    rw [one_sub_div hκ.ne', div_le_div_iff₀ (by positivity) hκ]
    nlinarith
  have h6 : (points k).real {x | (⟨k, x⟩ : Batch) ∈ Flat q y} ≤
      (points k).real {x | Calm k κ (2*y+√q) x} := by
    refine ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_)
    filter_upwards [points_inside k] with x hx h
    exact flat_calm hx hy (abs_le.mpr ⟨by linarith, by linarith⟩) h
  refine (mul_le_mul h5 h6 measureReal_nonneg (h5.trans' (by positivity))).trans ?_
  refine (ballot_low k hκ).trans ?_
  refine ENNReal.toReal_mono (by finiteness) (measure_mono_ae ?_)
  filter_upwards [points_inside k] with x hx ⟨h7, h8⟩
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [(count_from hx u).1]
    refine ⟨?_, count_upto hx (g := fun u => κ*u) (by fun_prop) (fun v hv => ?_) hu⟩
    · have h10 := (abs_le.mp (h7 0 u le_rfl hu.1 hu.2)).1
      rw [card_countIn, (count_from hx u).2] at h10
      have h11 : (countIn (Iio u) ⟨k, x⟩ : ℝ) ≤ countIn (Iic u) ⟨k, x⟩ :=
        Nat.cast_le.mpr (countIn_mono Iio_subset_Iic_self _)
      have : (q-κ)*u ≤ √q := (mul_le_of_le_one_right (by linarith) hu.2).trans (by linarith)
      linarith
    · have h9 := h8 v hv
      change (Nat.card {i // x i ∈ Iio v} : ℝ) ≤ κ*v at h9
      rwa [card_countIn (Iio v)] at h9
  · change (countIn (Ioc 0 1) ⟨k, x⟩ : ℝ) ≤ κ - √q
    rw [(count_from hx 1).1, (count_full hx).1]
    exact h4

/-! ### Mixture over the number of points -/

theorem unit_law (q : ℝ≥0) {E : Set Batch} (hE : MeasurableSet[countField (Ioc 0 1)] E) :
    HasSum (fun k => (poissonMeasure q).real {k} * (points k).real {x | (⟨k, x⟩ : Batch) ∈ E})
      ((poissonSample uniformTime q).real E) :=
  points_law q q (φ := id) measurable_id measurableSet_Ioc
    (fun S _ _ => by rw [uniform_ico]; rfl) hE

theorem mix_lower (q : ℝ≥0) {E : Set Batch} (hE : MeasurableSet[countField (Ioc 0 1)] E)
    {R : Finset ℕ} {j : ℕ → ℕ} (hj : j.Injective) {a y C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h1 : ∀ k ∈ R, (poissonMeasure q).real {k} ≤ C * (poissonMeasure q).real {j k})
    (h2 : ∀ k ∈ R, a * (points (j k)).real {x | (⟨j k, x⟩ : Batch) ∈ Flat q y} ≤
      (points k).real {x | (⟨k, x⟩ : Batch) ∈ E}) :
    a * ((poissonMeasure q).real R - C * (poissonSample uniformTime q).real (Flat q y)ᶜ) ≤
      (poissonSample uniformTime q).real E := by
  let p (k : ℕ) := (poissonMeasure q).real {k}
  let g (k : ℕ) := (points k).real {x | (⟨k, x⟩ : Batch) ∈ Flat q y}
  have hp0 (k) : 0 ≤ p k := measureReal_nonneg
  have : ∀ k, IsProbabilityMeasure (points k) := fun k => inferInstance
  have hg1 (k) : g k ≤ 1 := measureReal_le_one
  have s1 := unit_law q (flat_meas q y)
  have s2 : HasSum p 1 := by
    simpa [p, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure q
  have s3 : HasSum (fun k => p k * (1 - g k)) ((poissonSample uniformTime q).real (Flat q y)ᶜ) := by
    rw [measureReal_compl (countField_le _ _ (flat_meas q y)), probReal_univ]
    simpa [p, g, mul_sub] using s2.sub s1
  have hR : (poissonMeasure q).real R = ∑ k ∈ R, p k := (sum_measureReal_singleton R).symm
  have h3 : ∑ k ∈ R, p (j k) * (1 - g (j k)) ≤ (poissonSample uniformTime q).real (Flat q y)ᶜ := by
    rw [← Finset.sum_image (f := fun k => p k * (1 - g k)) hj.injOn]
    exact sum_le_hasSum _ (fun k _ => mul_nonneg (hp0 k) (sub_nonneg.mpr (hg1 k))) s3
  have h4 : ∑ k ∈ R, p k * (points k).real {x | (⟨k, x⟩ : Batch) ∈ E} ≤
      (poissonSample uniformTime q).real E :=
    sum_le_hasSum _ (fun k _ => mul_nonneg (hp0 k) measureReal_nonneg) (unit_law q hE)
  refine le_trans ?_ h4
  calc a * ((poissonMeasure q).real R - C * (poissonSample uniformTime q).real (Flat q y)ᶜ)
      ≤ a * (∑ k ∈ R, p k - C * ∑ k ∈ R, p (j k) * (1 - g (j k))) := by
        rw [hR]; gcongr
    _ = ∑ k ∈ R, a * (p k - C * p (j k) * (1 - g (j k))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h5 : p k * (1 - g (j k)) ≤ C * p (j k) * (1 - g (j k)) :=
          mul_le_mul_of_nonneg_right (h1 k hk) (sub_nonneg.mpr (hg1 _))
        calc a * (p k - C * p (j k) * (1 - g (j k))) ≤ a * (p k * g (j k)) :=
              mul_le_mul_of_nonneg_left (by linarith) ha
          _ = p k * (a * g (j k)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (h2 k hk) (hp0 k)

/-- **The start of the path on both sides.** -/
theorem near_start : ∃ c B Q : ℝ, 0 < c ∧ 0 < B ∧ 4 ≤ Q ∧ ∀ (q : ℝ≥0) (κ : ℝ), Q ≤ q →
    (q ≤ κ → κ ≤ q+√q → c/√q ≤ (poissonSample uniformTime q).real (High q κ B)) ∧
    (q-√q ≤ κ → κ ≤ q → c/√q ≤ (poissonSample uniformTime q).real (Low q κ B)) := by
  obtain ⟨c, hc, hm⟩ := tube_mass (show (0:ℝ) < 3 by norm_num)
  obtain ⟨Q, hQ⟩ := hm (1/2) (by norm_num) (by norm_num)
  obtain ⟨x, hx, hxc⟩ : ∃ x : ℝ, 0 < x ∧ 10*Real.exp (-x) ≤ c/4 := by
    have h : Tendsto (fun x : ℝ => 10*Real.exp (-x)) atTop (𝓝 (10*0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul 10
    rw [mul_zero] at h
    obtain ⟨x, h1, h2⟩ := ((h.eventually_le_const (show 0 < c/4 by positivity)).and
      (eventually_gt_atTop 0)).exists
    exact ⟨x, h2, h1⟩
  let D := √(2*x) + 2*x/3
  have hD : 0 ≤ D := by positivity
  refine ⟨c/20, 6*D+5, max Q 4, by positivity, by positivity, le_max_right _ _,
    fun q κ hq => ?_⟩
  have hq4 : (4:ℝ) ≤ q := (le_max_right _ _).trans hq
  have hs : 2 ≤ √(q:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hs0 : 0 < √(q:ℝ) := by linarith
  have hss : √(q:ℝ)*√q = q := Real.mul_self_sqrt (by linarith)
  set y := √(2*q*x) + 2*x/3
  have hy : 0 ≤ y := by positivity
  have hyD : y ≤ D*√q := by
    have h1 : √(2*q*x) = √(2*x)*√q := by rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have h2 : 2*x/3 ≤ 2*x/3*√q := le_mul_of_one_le_right (by positivity) (by linarith)
    change √(2*q*x) + 2*x/3 ≤ (√(2*x)+2*x/3)*√q
    rw [h1]; linarith
  have hflat := flat_prob q (NNReal.coe_pos.mp (by linarith)) hx
  -- numbers of points near a target
  have range (z : ℝ) (hz : |z| ≤ 3) : ∃ R : Finset ℕ, c/2 ≤ (poissonMeasure q).real R ∧
      ∀ k ∈ R, (z-1/2)*√q ≤ k-q ∧ k-q ≤ (z+1/2)*√q := by
    have h := hQ q z ((le_max_left _ _).trans hq) hz
    have hsub : ∀ k ∈ {k : ℕ | |((k:ℝ)-(q:ℝ))/√(q:ℝ) - z| ≤ 1/2},
        (z-1/2)*√q ≤ k-q ∧ k-q ≤ (z+1/2)*√q := fun k hk => by
      have hk' : |((k:ℝ)-(q:ℝ))/√(q:ℝ) - z| ≤ 1/2 := hk
      have := abs_le.mp hk'
      rw [← le_div_iff₀ hs0, ← div_le_iff₀ hs0]
      constructor <;> linarith
    have hfin : {k : ℕ | |((k:ℝ)-(q:ℝ))/√(q:ℝ) - z| ≤ 1/2}.Finite :=
      (finite_Iic ⌈(q:ℝ)+(z+1/2)*√q⌉₊).subset fun k hk => by
        have h1 := (hsub k hk).2
        exact Nat.cast_le.mp ((by linarith : (k:ℝ) ≤ q+(z+1/2)*√q).trans (Nat.le_ceil _))
    refine ⟨hfin.toFinset, ?_, fun k hk => hsub k (hfin.mem_toFinset.mp hk)⟩
    rw [hfin.coe_toFinset]; linarith
  have fin {a P : ℝ} (ha : 1/(5*√(q:ℝ)) ≤ a) {R : Finset ℕ} (hR : c/2 ≤ (poissonMeasure q).real R)
      (h : a * ((poissonMeasure q).real R -
        5 * (poissonSample uniformTime q).real (Flat q y)ᶜ) ≤ P) :
      c/20/√q ≤ P := by
    have h1 : c/4 ≤ (poissonMeasure q).real R -
        5 * (poissonSample uniformTime q).real (Flat q y)ᶜ := by linarith
    calc c/20/√q = 1/(5*√q) * (c/4) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul ha h1 (by positivity) (ha.trans' (by positivity))
      _ ≤ P := h
  constructor
  · intro h1 h2
    have e1 : (κ-q)/√q ≤ 1 := (div_le_one hs0).mpr (by linarith)
    have e0 : 0 ≤ (κ-q)/√q := div_nonneg (by linarith) hs0.le
    have e2 : (κ-q)/√q*√q = κ-q := div_mul_cancel₀ _ hs0.ne'
    generalize (κ-q)/√q = z at e0 e1 e2
    obtain ⟨R, hR, hk⟩ := range (z+3/2) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hk' (k) (h : k ∈ R) : κ+√q ≤ k ∧ k ≤ κ+2*√(q:ℝ) := by
      have := hk k h
      constructor <;> nlinarith
    refine fin (a := 1/(5*√q)) le_rfl hR (mix_lower q (high_meas _ _ _) (j := fun k => k+1)
      (add_left_injective 1) (by positivity) (by norm_num) (fun k h => ?_) fun k h => ?_)
    · obtain ⟨h3, h4⟩ := hk' k h
      rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ]
      push_cast
      have h5 : ((k:ℝ)+1) ≤ 5*q := by nlinarith
      have h6 : 5*(Real.exp (-(q:ℝ)) * (q:ℝ)^(k+1)/(((k:ℝ)+1)*k.factorial)) =
          Real.exp (-(q:ℝ)) * (q:ℝ)^k/k.factorial * (5*q/((k:ℝ)+1)) := by
        rw [pow_succ]; field_simp
      rw [h6]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr h5)
    · exact high_points (by linarith) h1 h2 hy (by nlinarith) (hk' k h).1 (hk' k h).2
  · intro h1 h2
    have e1 : (κ-q)/√q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs0.le
    have e0 : -1 ≤ (κ-q)/√q := by rw [le_div_iff₀ hs0]; linarith
    have e2 : (κ-q)/√q*√q = κ-q := div_mul_cancel₀ _ hs0.ne'
    generalize (κ-q)/√q = z at e0 e1 e2
    obtain ⟨R, hR, hk⟩ := range (z-3/2) (abs_le.mpr ⟨by linarith, by linarith⟩)
    refine fin (a := 1/√q) (one_div_le_one_div_of_le hs0 (by linarith)) hR
      (mix_lower q (low_meas _ _ _) (j := id) Function.injective_id (by positivity) (by norm_num)
        (fun k h => ?_) fun k h => ?_)
    · exact le_mul_of_one_le_left measureReal_nonneg (by norm_num)
    · have := (hk k h).2
      exact low_points hq4 h1 h2 hy (by nlinarith) (by change (k:ℝ) ≤ κ-√q; linarith)

end OracleCount.CLT
