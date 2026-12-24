module

public import FrequencyRule.Risk

/-! # The low frequencies of a histogram are those of the sample

`gapF X B` is the empirical distribution function minus the integral of the histogram. It vanishes
at the knots, so its norm is small when the bins are short (`gap_sq`). By parts, the first m
frequencies of the histogram and of the sample differ by at most π m ‖gap‖ (`low_close`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {D : ℝ → ℝ} {w x : ℝ} {e : ℝ × ℝ}

/-- D bounds the count errors of all intervals within w of a point. -/
def ErrBound (f : ℝ → ℝ) (X : Fin n → ℝ) (w : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ x l r, 0 ≤ l → l ≤ r → r ≤ 1 → |l - x| ≤ w → |r - x| ≤ w → |massErr (ext f) X l r| ≤ D x

/-- Integrals over the bins add up. -/
theorem bins_sum (hB : FreePartition B) {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1) :
    ∑ e ∈ B, ∫ x in e.1..e.2, φ x = ∫ x in (0:ℝ)..1, φ x := by
  have hi : IntegrableOn φ (Ico 0 1) volume := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hφ
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    ← hB.union_eq, integral_biUnion_finset B (fun _ _ => measurableSet_Ico) hB.disjoint fun e he =>
      hi.mono_set (Ico_subset_Ico (hB.proper e he).1 (hB.proper e he).2.2)]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [intervalIntegral.integral_of_le (hB.proper e he).2.1.le, ← integral_Ico_eq_integral_Ioc]

theorem bin_int {φ : ℝ → ℝ} (hB : FreePartition B) (he : e ∈ B)
    (hφ : IntervalIntegrable φ volume 0 1) : IntervalIntegrable φ volume e.1 e.2 := by
  obtain ⟨h0, h1, h2⟩ := hB.proper e he
  refine hφ.mono_set ?_
  rw [uIcc_of_le h1.le, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc h0 h2

/-- The empirical distribution function minus the integral of the histogram. -/
def gapF (X : Fin n → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  leftCDF X x - ∫ t in (0:ℝ)..x, histogram X B t

/-- The distribution function, bin by bin. -/
theorem leftCDF_bins (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) (x : ℝ) :
    leftCDF X x = ∑ e ∈ B, sampleMass X (min x e.1) (min x e.2) := by
  simp only [leftCDF, sampleMass]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : X i < x
  · obtain ⟨e, he, hie⟩ := hB.covers _ (hX i)
    rw [Finset.sum_eq_single e]
    · rw [ite_eq_left hi, ite_eq_left ⟨(min_le_right _ _).trans hie.1, lt_min hi hie.2⟩]
    · intro e' he' hne
      refine ite_eq_right fun h => ?_
      refine disjoint_left.mp (hB.disjoint he' he hne) ⟨?_, h.2.trans_le (min_le_right _ _)⟩ hie
      rcases min_le_iff.mp h.1 with h' | h'
      · exact (hi.not_ge h').elim
      · exact h'
    · exact fun h => (h he).elim
  · rw [ite_eq_right hi, Finset.sum_eq_zero fun e _ => ?_]
    exact ite_eq_right fun h => hi (h.2.trans_le (min_le_left _ _))

/-- The integral of the histogram, bin by bin. -/
theorem histogram_int (hB : FreePartition B) (X : Fin n → ℝ) (hx : 0 ≤ x) :
    ∫ t in (0:ℝ)..x, histogram X B t =
      ∑ e ∈ B, sampleHeight X e.1 e.2 * (min x e.2 - min x e.1) := by
  unfold histogram
  have hi (e : ℝ × ℝ) : IntervalIntegrable
      ((Ico e.1 e.2).indicator fun _ => sampleHeight X e.1 e.2) volume 0 x :=
    ((integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by simp))).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum fun e _ => hi e]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h0, h1, -⟩ := hB.proper e he
  rw [intervalIntegral.integral_of_le hx, ← integral_Ico_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_comm,
    Ico_inter_Ico, max_eq_right h0, Real.volume_real_Ico]
  congr 1
  rcases le_total x e.1 with h | h
  · rw [min_eq_left (h.trans h1.le), min_eq_left h, sub_self, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr (le_min h h1.le))]

theorem gap_bin (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) (he : e ∈ B)
    (hx : x ∈ Icc e.1 e.2) :
    gapF X B x = sampleMass X e.1 x - sampleHeight X e.1 e.2 * (x - e.1) := by
  obtain ⟨h0, h1, h2⟩ := hB.proper e he
  rw [gapF, leftCDF_bins hX hB, histogram_int hB X (h0.trans hx.1), ← Finset.sum_sub_distrib,
    Finset.sum_eq_single e]
  · rw [min_eq_right hx.1, min_eq_left hx.2]
  · intro e' he' hne
    obtain ⟨h0', h1', h2'⟩ := hB.proper e' he'
    rcases (hB.sep e' he' e he).resolve_left hne with h | h
    · rw [min_eq_right (h.trans hx.1), min_eq_right (h1'.le.trans (h.trans hx.1)), sampleHeight,
        div_mul_cancel₀ _ (sub_pos.mpr h1').ne', sub_self]
    · rw [min_eq_left (hx.2.trans h), min_eq_left (hx.2.trans (h.trans h1'.le)), sub_self, mul_zero,
        sub_zero, sampleMass_eq X le_rfl, sub_self]
  · exact fun h => (h he).elim

/-- The histogram has integral 1. -/
theorem histogram_one (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) :
    ∫ t in (0:ℝ)..1, histogram X B t = 1 := by
  have h : leftCDF X 1 = 1 := by
    have : (n:ℝ) ≠ 0 := by positivity
    simp [leftCDF, fun i => (hX i).2, this]
  refine Eq.trans ?_ h
  rw [histogram_int hB X zero_le_one, leftCDF_bins hX hB]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h0, h1, h2⟩ := hB.proper e he
  rw [min_eq_right h2, min_eq_right (h1.le.trans h2), sampleHeight,
    div_mul_cancel₀ _ (sub_pos.mpr h1).ne']

/-! ### The norm of the gap -/

theorem sq_int_deriv (h : H1Density f) (he : e.1 < e.2) (h0 : 0 ≤ e.1) (h1 : e.2 ≤ 1) :
    (∫ t in e.1..e.2, |deriv f t|) ^ 2 ≤ (e.2 - e.1) * ∫ t in e.1..e.2, deriv f t ^ 2 := by
  have hs : uIcc e.1 e.2 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le he.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 h1
  have := integral_cauchy he (g := fun t => |deriv f t|)
    ((h.ac.intervalIntegrable_deriv.mono_set hs).abs)
    (by simpa only [sq_abs] using h.sq.mono_set hs)
  simpa only [sq_abs] using this

/-- On an interval f varies by at most the integral of |f'|. -/
theorem slope_var (h : H1Density f) {a b s t : ℝ} (h0 : 0 ≤ a) (h1 : b ≤ 1)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |ext f t - ext f s| ≤ ∫ u in a..b, |deriv f u| := by
  have hab := hs.1.trans hs.2
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hsub' : uIcc s t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one]; exact hsub.trans (Icc_subset_Icc h0 h1)
  have hi : IntervalIntegrable (fun u => |deriv f u|) volume a b := by
    refine (h.ac.intervalIntegrable_deriv.mono_set ?_).abs
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 h1
  rw [ext_eq ⟨h0.trans hs.1, hs.2.trans h1⟩, ext_eq ⟨h0.trans ht.1, ht.2.trans h1⟩,
    ← (h.ac.mono hsub').integral_deriv_eq_sub]
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi)
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun u hu => ?_)
  exact ⟨(le_min hs.1 ht.1).trans_lt hu.1, hu.2.trans (max_le hs.2 ht.2)⟩

/-- Deviation of the distribution function from its chord. -/
theorem chord_le (h : H1Density f) (he : e.1 < e.2) (h0 : 0 ≤ e.1) (h1 : e.2 ≤ 1)
    (hx : x ∈ Icc e.1 e.2) :
    |chordDev (ext f) e.1 x e.2| ≤ 2 * (e.2 - e.1) * ∫ u in e.1..e.2, |deriv f u| := by
  set L := ∫ u in e.1..e.2, |deriv f u|
  set F := ext f
  have hF := h.dens.cont
  have key (y : ℝ) (hy : y ∈ Icc e.1 e.2) :
      |prim F y - prim F e.1 - F e.1 * (y - e.1)| ≤ L * (y - e.1) := by
    have e1 : prim F y - prim F e.1 - F e.1 * (y - e.1) = ∫ t in e.1..y, (F t - F e.1) := by
      rw [prim_sub hF, intervalIntegral.integral_sub (hF.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_comm (F e.1)]
    rw [e1, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L) fun t ht => ?_).trans_eq
      (by rw [abs_of_nonneg (by linarith [hy.1])])
    rw [uIoc_of_le hy.1] at ht
    exact slope_var h h0 h1 (left_mem_Icc.mpr he.le) ⟨ht.1.le, ht.2.trans hy.2⟩
  have hw := sub_pos.mpr he
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg_of_forall he.le fun _ => abs_nonneg _
  have k1 := key x hx
  have k2 := key e.2 (right_mem_Icc.mpr he.le)
  have hθ : 0 ≤ (x - e.1)/(e.2 - e.1) := div_nonneg (by linarith [hx.1]) hw.le
  have hθ1 : (x - e.1)/(e.2 - e.1) ≤ 1 := (div_le_one hw).mpr (by linarith [hx.2])
  have e2 : chordDev F e.1 x e.2 = (x - e.1)/(e.2 - e.1) *
      (prim F e.2 - prim F e.1 - F e.1 * (e.2 - e.1)) -
        (prim F x - prim F e.1 - F e.1 * (x - e.1)) := by
    rw [chordDev]; field_simp; ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hθ]
  have k3 := mul_le_mul hθ1 k2 (abs_nonneg _) zero_le_one
  have k4 : L * (x - e.1) ≤ L * (e.2 - e.1) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hL
  linarith

theorem gap_le (h : H1Density f) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : Short w B)
    (hD : ErrBound f X w D) (he : e ∈ B) (hx : x ∈ Icc e.1 e.2) :
    gapF X B x ^ 2 ≤ 8 * D x ^ 2 + 8 * w ^ 3 * ∫ u in e.1..e.2, deriv f u ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := hB.1.proper e he
  have hw := hB.2 e he
  have hl := sub_pos.mpr h1
  have a1 := hD x e.1 x h0 hx.1 (hx.2.trans h2) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    (by rw [sub_self, abs_zero]; linarith)
  have a2 := hD x e.1 e.2 h0 h1.le h2 (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
    (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  have a3 := chord_le h h1 h0 h2 hx
  have a4 := sq_int_deriv h h1 h0 h2
  set L := ∫ u in e.1..e.2, |deriv f u|
  set J := ∫ u in e.1..e.2, deriv f u ^ 2
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg_of_forall h1.le fun _ => abs_nonneg _
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall h1.le fun _ => sq_nonneg _
  have hθ : 0 ≤ (x - e.1)/(e.2 - e.1) := div_nonneg (by linarith [hx.1]) hl.le
  have hθ1 : (x - e.1)/(e.2 - e.1) ≤ 1 := (div_le_one hl).mpr (by linarith [hx.2])
  have e1 : gapF X B x = massErr (ext f) X e.1 x -
      (x - e.1)/(e.2 - e.1) * massErr (ext f) X e.1 e.2 - chordDev (ext f) e.1 x e.2 := by
    rw [gap_bin hX hB.1 he hx, massErr, massErr, chordDev, sampleHeight]; field_simp; ring
  have b1 : |gapF X B x| ≤ 2 * D x + 2 * (e.2 - e.1) * L := by
    rw [e1]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add ((abs_sub _ _).trans (add_le_add a1 ?_)) a3).trans_eq
      (by ring : D x + 1 * D x + _ = _)
    rw [abs_mul, abs_of_nonneg hθ]
    exact mul_le_mul hθ1 a2 (abs_nonneg _) zero_le_one
  have hD0 : 0 ≤ D x := (abs_nonneg _).trans a1
  have b2 := pow_le_pow_left₀ (abs_nonneg _) b1 2
  rw [sq_abs] at b2
  have b3 : ((e.2 - e.1) * L) ^ 2 ≤ w ^ 3 * J := by
    calc ((e.2 - e.1) * L) ^ 2 = (e.2 - e.1)^2 * L^2 := by ring
      _ ≤ (e.2 - e.1)^2 * ((e.2 - e.1) * J) := by gcongr
      _ = (e.2 - e.1)^3 * J := by ring
      _ ≤ w^3 * J := by gcongr
  nlinarith [sq_nonneg (2 * D x - 2 * ((e.2 - e.1) * L))]

theorem gap_int (hB : FreePartition B) (X : Fin n → ℝ) : IntervalIntegrable (gapF X B) volume 0 1 :=
  (leftCDF_mono X).intervalIntegrable.sub
    ((hB.histogram_integrable X).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp)).continuousOn.intervalIntegrable

theorem gap_memLp (hB : FreePartition B) (X : Fin n → ℝ) : MemLp (gapF X B) 2 unitVol := by
  have h1 : MemLp (leftCDF X) 2 unitVol := by
    refine MemLp.of_bound (leftCDF_mono X).measurable.aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ leftCDF X x :=
      div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> simp) (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, abs_of_nonneg h0, leftCDF]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    split_ifs <;> simp
  have hc : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, histogram X B t) (Icc 0 1) := by
    have := ((hB.histogram_integrable X).absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp)).continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  refine h1.sub ?_
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine MemLp.of_bound ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)

/-- **The gap is small for short bins.** -/
theorem gap_sq (h : H1Density f) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : Short w B)
    (hD : ErrBound f X w D) (hD2 : MemLp D 2 unitVol) (hw : 0 ≤ w) :
    ∫ x in (0:ℝ)..1, gapF X B x ^ 2 ≤ 8 * (∫ x in (0:ℝ)..1, D x ^ 2) +
      8 * w ^ 4 * ∫ x in (0:ℝ)..1, deriv f x ^ 2 := by
  have i1 := memLp_sq_int (gap_memLp hB.1 X)
  have i2 := memLp_sq_int hD2
  rw [← bins_sum hB.1 i1, ← bins_sum hB.1 i2, ← bins_sum hB.1 h.sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h0, h1, h2⟩ := hB.1.proper e he
  set J := ∫ u in e.1..e.2, deriv f u ^ 2
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall h1.le fun _ => sq_nonneg _
  refine (intervalIntegral.integral_mono_on h1.le (bin_int hB.1 he i1)
    (((bin_int hB.1 he i2).const_mul 8).add intervalIntegrable_const)
    fun x hx => gap_le h hX hB hD he hx).trans ?_
  rw [intervalIntegral.integral_add ((bin_int hB.1 he i2).const_mul 8) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have : (e.2 - e.1) * (8 * w^3 * J) ≤ w * (8 * w^3 * J) :=
    mul_le_mul_of_nonneg_right (hB.2 e he) (by positivity)
  linarith [this.trans_eq (by ring : _ = 8 * w^4 * J)]

/-! ### Integration by parts -/

theorem step_int {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ') {y b : ℝ}
    {a : ℝ} (hy : y ∈ Ico a b) :
    IntervalIntegrable (fun t => (if y < t then (1:ℝ) else 0) * φ' t) volume a b ∧
      ∫ t in a..b, (if y < t then (1:ℝ) else 0) * φ' t = φ b - φ y := by
  have e : (fun t => (if y < t then (1:ℝ) else 0) * φ' t) = (Ioi y).indicator φ' := by
    funext t; by_cases ht : y < t <;> simp [indicator, ht]
  have hab := hy.1.trans hy.2.le
  rw [e]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hc.intervalIntegrable a b)).indicator measurableSet_Ioi
  · rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Ioi,
      Ioc_inter_Ioi, sup_eq_right.mpr hy.1, ← intervalIntegral.integral_of_le hy.2.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hφ x)
      (hc.intervalIntegrable _ _)

/-- By parts, for the sample minus the histogram. -/
theorem gap_parts (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B)
    {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hc : Continuous φ') :
    (∫ x in (0:ℝ)..1, histogram X B x * φ x) - (∑ i, φ (X i)) / n =
      ∫ x in (0:ℝ)..1, gapF X B x * φ' x := by
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hh := hB.histogram_integrable X
  have hac := hh.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have h1 := parts hac hφ hc
  rw [histogram_one hn hX hB, intervalIntegral.integral_same, one_mul, zero_mul, sub_zero] at h1
  have h2 : ∫ x in (0:ℝ)..1, deriv (fun y => ∫ t in (0:ℝ)..y, histogram X B t) x * φ x =
      ∫ x in (0:ℝ)..1, histogram X B x * φ x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hh.ae_hasDerivAt_integral] with x hx hx'
    rw [(hx (uIoc_subset_uIcc hx') 0 (by simp)).deriv]
  rw [h2] at h1
  have h3 : ∫ x in (0:ℝ)..1, leftCDF X x * φ' x = φ 1 - (∑ i, φ (X i)) / n := by
    have e (x : ℝ) : leftCDF X x * φ' x =
        (∑ i, (if X i < x then (1:ℝ) else 0) * φ' x) / n := by
      rw [leftCDF, div_mul_eq_mul_div, Finset.sum_mul]
    simp_rw [e]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_finsetSum fun i _ => (step_int hφ hc (hX i)).1]
    simp_rw [fun i => (step_int hφ hc (hX i)).2]
    rw [Finset.sum_sub_distrib, sub_div]
    simp [hn0]
  have h4 : IntervalIntegrable (fun x => leftCDF X x * φ' x) volume 0 1 :=
    (leftCDF_mono X).intervalIntegrable.mul_continuousOn hc.continuousOn
  have h5 : IntervalIntegrable (fun x => (∫ t in (0:ℝ)..x, histogram X B t) * φ' x) volume 0 1 :=
    hac.continuousOn.intervalIntegrable.mul_continuousOn hc.continuousOn
  have h6 : ∫ x in (0:ℝ)..1, gapF X B x * φ' x = (∫ x in (0:ℝ)..1, leftCDF X x * φ' x) -
      ∫ x in (0:ℝ)..1, (∫ t in (0:ℝ)..x, histogram X B t) * φ' x := by
    rw [← intervalIntegral.integral_sub h4 h5]
    exact intervalIntegral.integral_congr fun x _ => sub_mul _ _ _
  rw [h6, h1, h3]; ring

theorem linPilot_cos (m : ℕ) (X : Fin n → ℝ) : linPilot (cosKer m) X =
    fun x => ∑ k ∈ Finset.range (m+1), (∑ i, cosB k (X i)) / n * cosB k x := by
  funext x
  simp only [linPilot, cosKer_eq]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]; ring

/-- **The low frequencies** of the histogram are close to those of the sample. -/
theorem low_close (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) (m : ℕ) :
    sqDist (lowPart m (histogram X B)) (linPilot (cosKer m) X) ≤
      (Real.pi * m) ^ 2 * ∫ x in (0:ℝ)..1, gapF X B x ^ 2 := by
  have hh := histogram_memLp X B
  have e : ∀ x, lowPart m (histogram X B) x - linPilot (cosKer m) X x =
      ∑ k ∈ Finset.range (m+1), (coef (histogram X B) k - (∑ i, cosB k (X i)) / n) * cosB k x := by
    intro x
    rw [lowPart_eq hh, linPilot_cos, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [sqDist]
  simp_rw [e]
  rw [cos_poly_sq, Finset.sum_range_succ']
  have h0 : coef (histogram X B) 0 - (∑ i, cosB 0 (X i)) / n = 0 := by
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    simp [coef, cosB_zero, histogram_one hn hX hB, hn0]
  rw [h0, zero_pow two_ne_zero, add_zero]
  refine le_trans (Finset.sum_le_sum (g := fun k => (Real.pi * m) ^ 2 *
    (∫ x in (0:ℝ)..1, gapF X B x * sinB (k+1) x) ^ 2) fun k hk => ?_) ?_
  · have h1 := gap_parts hn hX hB (cosB_deriv (Nat.succ_pos k)) (by fun_prop)
    have h2 : ∫ x in (0:ℝ)..1, gapF X B x * (-(Real.pi * (k+1:ℕ)) * sinB (k+1) x) =
        -(Real.pi * (k+1:ℕ)) * ∫ x in (0:ℝ)..1, gapF X B x * sinB (k+1) x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [coef, h1, h2, mul_pow, neg_sq]
    have h3 : ((k+1:ℕ):ℝ) ≤ m := by exact_mod_cast Finset.mem_range.mp hk
    have := Real.pi_pos
    gcongr
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine le_trans (le_of_eq ?_) (sin_bessel (gap_memLp hB X) m)
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => (∫ x in (0:ℝ)..1,
      gapF X B x * sinB k x) ^ 2) 0 m 1]
    rfl

end OracleCount.FrequencyRule
