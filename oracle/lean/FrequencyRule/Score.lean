module

public import FrequencyRule.Low

/-! # The least squares term and the comparison of two histograms

`score_bounds`: up to a term that does not depend on the histogram, the least squares criterion is
at most the loss in absolute value, plus an error. `fit_compare`: the loss of a minimizer of
penalty + δ · criterion against the loss of any histogram with short bins. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {D : ℝ → ℝ} {w : ℝ} {e : ℝ × ℝ} {m : ℕ}

/-- The sum of f over the observations in a bin. -/
def binSum (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ :=
  (∑ i, if e.1 ≤ X i ∧ X i < e.2 then f (X i) else 0) / n

/-! ### Integration by parts on one bin -/

private theorem jump_int (h : H1Density f) {a b y : ℝ} (h0 : 0 ≤ a) (hab : a < b) (h1 : b ≤ 1) :
    IntervalIntegrable (fun t => (if a ≤ y ∧ y < t then (1:ℝ) else 0) * deriv f t) volume a b ∧
      ∫ t in a..b, (if a ≤ y ∧ y < t then (1:ℝ) else 0) * deriv f t =
        if a ≤ y ∧ y < b then ext f b - ext f y else 0 := by
  have hs : uIcc a b ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 h1
  have hi := h.ac.intervalIntegrable_deriv.mono_set hs
  by_cases ha : a ≤ y
  swap
  · simp [ha]
  have e1 : (fun t => (if a ≤ y ∧ y < t then (1:ℝ) else 0) * deriv f t) =
      (Ioi y).indicator (deriv f) := by
    funext t; by_cases ht : y < t <;> simp [indicator, ht, ha]
  rw [e1]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le] at hi ⊢
    exact hi.indicator measurableSet_Ioi
  rw [intervalIntegral.integral_of_le hab.le, setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi, sup_eq_right.mpr ha]
  by_cases hb : y < b
  · rw [ite_eq_left ⟨ha, hb⟩, ← intervalIntegral.integral_of_le hb.le,
      ext_eq ⟨h0.trans hab.le, h1⟩, ext_eq ⟨h0.trans ha, hb.le.trans h1⟩]
    refine (h.ac.mono ?_).integral_deriv_eq_sub
    rw [uIcc_of_le hb.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc (h0.trans ha) h1
  · rw [ite_eq_right fun h' => hb h'.2, Ioc_eq_empty (fun h' => hb h'), setIntegral_empty]

theorem bin_parts (h : H1Density f) (X : Fin n → ℝ) (h0 : 0 ≤ e.1) (he : e.1 < e.2) (h1 : e.2 ≤ 1) :
    IntervalIntegrable (fun t => massErr (ext f) X e.1 t * deriv f t) volume e.1 e.2 ∧
    binSum (ext f) X e - (∫ t in e.1..e.2, ext f t ^ 2) = ext f e.2 * massErr (ext f) X e.1 e.2 -
      ∫ t in e.1..e.2, massErr (ext f) X e.1 t * deriv f t := by
  have hs : uIcc e.1 e.2 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le he.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 h1
  have hc := h.dens.cont
  have hj (i : Fin n) := jump_int h (y := X i) h0 he h1
  have e1 (t : ℝ) : sampleMass X e.1 t * deriv f t =
      (∑ i, (if e.1 ≤ X i ∧ X i < t then (1:ℝ) else 0) * deriv f t) / n := by
    rw [sampleMass, div_mul_eq_mul_div, Finset.sum_mul]
  have i1 : IntervalIntegrable (fun t => sampleMass X e.1 t * deriv f t) volume e.1 e.2 := by
    simp_rw [e1]
    have := (IntervalIntegrable.sum Finset.univ fun i _ => (hj i).1).div_const (n:ℝ)
    simpa only [Finset.sum_apply] using this
  have i2 : IntervalIntegrable (fun t => (prim (ext f) t - prim (ext f) e.1) * deriv f t)
      volume e.1 e.2 :=
    (h.ac.intervalIntegrable_deriv.mono_set hs).continuousOn_mul
      ((prim_cont hc).sub continuous_const).continuousOn
  have e2 (t : ℝ) : massErr (ext f) X e.1 t * deriv f t = sampleMass X e.1 t * deriv f t -
      (prim (ext f) t - prim (ext f) e.1) * deriv f t := by rw [massErr]; ring
  have s1 : ∫ t in e.1..e.2, sampleMass X e.1 t * deriv f t =
      ext f e.2 * sampleMass X e.1 e.2 - binSum (ext f) X e := by
    simp_rw [e1]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum fun i _ => (hj i).1]
    simp_rw [fun i => (hj i).2]
    rw [binSum, sampleMass, mul_div_assoc', ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have s2 : ∫ t in e.1..e.2, (prim (ext f) t - prim (ext f) e.1) * deriv f t =
      ext f e.2 * (prim (ext f) e.2 - prim (ext f) e.1) - ∫ t in e.1..e.2, ext f t ^ 2 := by
    have h2 := parts (h.ac.mono hs) (fun x => (prim_deriv hc x).sub_const (prim (ext f) e.1)) hc
    rw [sub_self, mul_zero, sub_zero, ← ext_eq (f := f) ⟨h0.trans he.le, h1⟩] at h2
    have h3 : ∫ t in e.1..e.2, f t * ext f t = ∫ t in e.1..e.2, ext f t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' := hs ht
      rw [uIcc_of_le zero_le_one] at ht'
      simp only [ext_eq ht', sq]
    have h4 : ∫ t in e.1..e.2, deriv f t * (prim (ext f) t - prim (ext f) e.1) =
        ∫ t in e.1..e.2, (prim (ext f) t - prim (ext f) e.1) * deriv f t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [h3, h4] at h2
    linarith
  simp_rw [e2]
  refine ⟨i1.sub i2, ?_⟩
  rw [intervalIntegral.integral_sub i1 i2, s1, s2, massErr]; ring

/-! ### One bin -/

/-- The least squares criterion on one bin against the loss on it. -/
theorem bin_score (h : H1Density f) (h0 : 0 ≤ e.1) (h1 : e.1 < e.2) (h2 : e.2 ≤ 1)
    (hw : e.2 - e.1 ≤ w) (hD : ErrBound f X w D) (hD2 : MemLp D 2 unitVol) :
    |-(sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)) - (∫ t in e.1..e.2, ext f t ^ 2) +
        2 * binSum (ext f) X e| ≤
      binLossOf (ext f) X e.1 e.2 + 2 * (2 * ∫ t in e.1..e.2, |deriv f t| * D t) := by
  have hl := sub_pos.mpr h1
  have hc := h.dens.cont
  have hs : uIcc e.1 e.2 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le h1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc h0 h2
  have hq : IntervalIntegrable (fun t => |deriv f t| * D t) volume e.1 e.2 :=
    (mul_int (deriv_memLp h).abs hD2).mono_set hs
  have hda : IntervalIntegrable (fun t => |deriv f t|) volume e.1 e.2 :=
    (h.ac.intervalIntegrable_deriv.mono_set hs).abs
  obtain ⟨i1, p1⟩ := bin_parts h X h0 h1 h2
  have near (t : ℝ) (ht : t ∈ Icc e.1 e.2) (r : ℝ) (hr : r ∈ Icc e.1 e.2) :
      |massErr (ext f) X e.1 r| ≤ D t :=
    hD t e.1 r h0 hr.1 (hr.2.trans h2) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hr.1, hr.2])
  have b1 : |∫ t in e.1..e.2, massErr (ext f) X e.1 t * deriv f t| ≤
      ∫ t in e.1..e.2, |deriv f t| * D t := by
    refine (intervalIntegral.abs_integral_le_integral_abs h1.le).trans
      (intervalIntegral.integral_mono_on h1.le i1.abs hq fun t ht => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (near t ht t ht) (abs_nonneg _)
  set G := massErr (ext f) X e.1 e.2 with hG
  set q := ∫ t in e.1..e.2, |deriv f t| * D t
  set L := ∫ t in e.1..e.2, |deriv f t|
  have b2 : L * |G| ≤ q := by
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on h1.le (hda.mul_const _) hq fun t ht =>
      mul_le_mul_of_nonneg_left (near t ht e.2 (right_mem_Icc.mpr h1.le)) (abs_nonneg _)
  set M := prim (ext f) e.2 - prim (ext f) e.1 with hM
  have b3 : |ext f e.2 - M / (e.2 - e.1)| ≤ L := by
    have e1 : ext f e.2 - M / (e.2 - e.1) =
        (∫ t in e.1..e.2, (ext f e.2 - ext f t)) / (e.2 - e.1) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
        ← prim_sub hc, intervalIntegral.integral_const, smul_eq_mul, ← hM]
      field_simp
    rw [e1, abs_div, abs_of_pos hl, div_le_iff₀ hl, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L) fun t ht => ?_).trans_eq
      (by rw [abs_of_pos hl])
    rw [uIoc_of_le h1.le] at ht
    exact slope_var h h0 h2 ⟨ht.1.le, ht.2⟩ (right_mem_Icc.mpr h1.le)
  have b4 : |(ext f e.2 - M / (e.2 - e.1)) * G| ≤ q := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right b3 (abs_nonneg _)).trans b2
  have l1 := loss_ge hc h1 (X := X)
  have l2 := loss_centered hc h1 0 (X := X)
  simp only [sub_zero, zero_mul] at l2
  rw [← hG] at l1 l2
  rw [← hM] at l2
  have m1 : sampleMass X e.1 e.2 = M + G := by rw [hG, hM, massErr]; ring
  set I := ∫ t in e.1..e.2, ext f t ^ 2
  set E := ∫ t in e.1..e.2, massErr (ext f) X e.1 t * deriv f t
  have m2 : -(sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)) - I + 2 * binSum (ext f) X e =
      binLossOf (ext f) X e.1 e.2 - 2 * (G ^ 2 / (e.2 - e.1)) +
        2 * ((ext f e.2 - M / (e.2 - e.1)) * G - E) := by
    rw [l2, m1, show binSum (ext f) X e = I + (ext f e.2 * G - E) by linarith]
    field_simp; ring
  rw [m2]
  have hG2 : 0 ≤ G ^ 2 / (e.2 - e.1) := by positivity
  rw [abs_le] at b1 b4 ⊢
  constructor <;> linarith [b1.1, b1.2, b4.1, b4.2]

/-! ### All bins -/

theorem histogram_sq (hB : FreePartition B) (X : Fin n → ℝ) :
    ∫ x in (0:ℝ)..1, histogram X B x ^ 2 = ∑ e ∈ B, sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1) := by
  rw [(hB.integrate X (fun c _ => c ^ 2) fun _ => continuous_const).2]
  refine Finset.sum_congr rfl fun e he => ?_
  have := sub_pos.mpr (hB.proper e he).2.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sampleHeight]; field_simp

theorem histogram_mean (hB : FreePartition B) (X : Fin n → ℝ) :
    (∑ i, histogram X B (X i)) / n = ∫ x in (0:ℝ)..1, histogram X B x ^ 2 := by
  rw [histogram_sq hB]
  simp only [histogram]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun e he => ?_
  have : ∑ i, (Ico e.1 e.2).indicator (fun _ => sampleHeight X e.1 e.2) (X i) =
      sampleHeight X e.1 e.2 * ∑ i, if e.1 ≤ X i ∧ X i < e.2 then (1:ℝ) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [indicator, mem_Ico]
  rw [this, mul_div_assoc, ← sampleMass, sampleHeight]; ring

theorem sum_bins (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : FreePartition B) (φ : ℝ → ℝ) :
    ∑ e ∈ B, binSum φ X e = (∑ i, φ (X i)) / n := by
  simp only [binSum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e, he, hie⟩ := hB.covers _ (hX i)
  rw [Finset.sum_eq_single e, ite_eq_left ⟨hie.1, hie.2⟩]
  · exact fun e' he' hne => ite_eq_right fun h =>
      disjoint_left.mp (hB.disjoint he' he hne) ⟨h.1, h.2⟩ hie
  · exact fun h => (h he).elim

/-- The least squares criterion of a histogram. -/
def score (X : Fin n → ℝ) (B : Bins) : ℝ :=
  (∫ x in (0:ℝ)..1, histogram X B x ^ 2) - 2 * ((∑ i, histogram X B (X i)) / n)

/-- The part of the criterion that does not depend on the histogram, with the sign changed. -/
def scoreBase (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  2 * ((∑ i, ext f (X i)) / n) - ∫ x in (0:ℝ)..1, ext f x ^ 2

theorem score_bins (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (h : H1Density f) (hB : FreePartition B) :
    score X B + scoreBase f X = ∑ e ∈ B, (-(sampleMass X e.1 e.2 ^ 2 / (e.2 - e.1)) -
      (∫ t in e.1..e.2, ext f t ^ 2) + 2 * binSum (ext f) X e) := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← histogram_sq hB,
    bins_sum hB (φ := fun t => ext f t ^ 2) ((h.dens.cont.pow 2).intervalIntegrable 0 1),
    ← Finset.mul_sum, sum_bins hX hB, score, scoreBase, histogram_mean hB]
  ring

/-- **The least squares term** is of the size of the loss. -/
theorem score_bounds (h : H1Density f) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hB : Short w B)
    (hD : ErrBound f X w D) (hD2 : MemLp D 2 unitVol) :
    |score X B + scoreBase f X| ≤
      histLoss f X B + 2 * (2 * ∫ x in (0:ℝ)..1, |deriv f x| * D x) := by
  rw [score_bins hX h hB.1, ← histLoss_ext, hB.1.histLoss_cont X h.dens.cont, lossOf,
    ← bins_sum hB.1 (φ := fun x => |deriv f x| * D x) (mul_int (deriv_memLp h).abs hD2), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun e he =>
      bin_score h (hB.1.proper e he).1 (hB.1.proper e he).2.1 (hB.1.proper e he).2.2 (hB.2 e he)
        hD hD2)

/-! ### Comparison -/

/-- B minimizes penalty + δ · criterion up to τ over the bins of length at most w. -/
def WeightFit {n : ℕ} (X : Fin n → ℝ) (w : ℝ) (m : ℕ) (δ τ : ℝ) (B : Bins) : Prop :=
  Short w B ∧ ∀ C, Short w C →
    highEnergy m (histogram X B) + δ * score X B ≤
      highEnergy m (histogram X C) + δ * score X C + τ

/-- The error in the penalty. -/
def lowErr (f : ℝ → ℝ) (X : Fin n → ℝ) (m : ℕ) (w V : ℝ) : ℝ :=
  2 * ((Real.pi * m) ^ 2 * (8 * V + 8 * w ^ 4 * ∫ x in (0:ℝ)..1, deriv f x ^ 2)) +
    2 * sqDist (linPilot (cosKer m) X) f

/-- The low frequencies of all histograms with short bins are close to f. -/
theorem low_err (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hB : Short w B) (hD : ErrBound f X w D) (hD2 : MemLp D 2 unitVol) (hw : 0 ≤ w) {V : ℝ}
    (hV : ∫ x in (0:ℝ)..1, D x ^ 2 ≤ V) (m : ℕ) :
    sqDist (lowPart m (histogram X B)) f ≤ lowErr f X m w V := by
  have hP : MemLp (lowPart m (histogram X B)) 2 unitVol :=
    cont_memLp (lowPart_cont (histogram_memLp X B) m)
  have hL : MemLp (linPilot (cosKer m) X) 2 unitVol :=
    cont_memLp (by rw [linPilot_cos]; fun_prop)
  set a := sqDist (lowPart m (histogram X B)) (linPilot (cosKer m) X)
  set b := sqDist (linPilot (cosKer m) X) f
  set c := sqDist (lowPart m (histogram X B)) f
  have ha : 0 ≤ a := sqDist_nonneg _ _
  have hb : 0 ≤ b := sqDist_nonneg _ _
  have hc : 0 ≤ c := sqDist_nonneg _ _
  have t1 : √c ≤ √a + √b := sqrt_sqDist_tri hP hL (h1_memLp h)
  have h1 : a ≤ (Real.pi * m) ^ 2 * (8 * V + 8 * w ^ 4 * ∫ x in (0:ℝ)..1, deriv f x ^ 2) := by
    refine (low_close hn hX hB.1 m).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    linarith [gap_sq h hX hB hD hD2 hw]
  have t2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) t1 2
  rw [Real.sq_sqrt hc] at t2
  rw [lowErr]
  nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- The energy above m is close to the loss. -/
theorem energy_close (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hB : Short w B) (hD : ErrBound f X w D) (hD2 : MemLp D 2 unitVol) (hw : 0 ≤ w) {V : ℝ}
    (hV : ∫ x in (0:ℝ)..1, D x ^ 2 ≤ V) (m : ℕ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ^ 2 ≤ lowErr f X m w V ∧
      √(histLoss f X B) ≤ √(highEnergy m (histogram X B)) + ρ ∧
      √(highEnergy m (histogram X B)) ≤ √(histLoss f X B) + ρ := by
  have hh := histogram_memLp X B
  have hf := h1_memLp h
  have hP : MemLp (lowPart m (histogram X B)) 2 unitVol := cont_memLp (lowPart_cont hh m)
  have h0 := sqDist_nonneg (lowPart m (histogram X B)) f
  refine ⟨√(sqDist (lowPart m (histogram X B)) f), Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt h0]; exact low_err h hn hX hB hD hD2 hw hV m
  · have := sqrt_sqDist_tri hh hP hf
    rw [histLoss_eq_sqDist, highEnergy]; linarith
  · have := sqrt_sqDist_tri hh hf hP
    rw [sqDist_comm f] at this
    rw [histLoss_eq_sqDist, highEnergy]; linarith

theorem sq_low {a e ρ t : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (_ : 0 ≤ ρ) (ht : 0 < t) (ht1 : t ≤ 1)
    (h : a ≤ e + ρ) : (1 - t) * a ^ 2 ≤ e ^ 2 + ρ ^ 2 / t := by
  have h2 : 0 ≤ (t * a - ρ) ^ 2 / t := by positivity
  have h3 : (t * a - ρ) ^ 2 / t = t * a ^ 2 - 2 * a * ρ + ρ ^ 2 / t := by field_simp; ring
  rw [h3] at h2
  have h4 : ρ ^ 2 ≤ ρ ^ 2 / t := (le_div_iff₀ ht).mpr (by nlinarith [sq_nonneg ρ])
  rcases le_total ρ a with h5 | h5
  · nlinarith
  · nlinarith [mul_nonneg ht.le (sq_nonneg a)]

theorem sq_up {a e ρ t : ℝ} (he : 0 ≤ e) (ht : 0 < t)
    (h : e ≤ a + ρ) : e ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1/t) * ρ ^ 2 := by
  have h2 : 0 ≤ (t * a - ρ) ^ 2 / t := by positivity
  have h3 : (t * a - ρ) ^ 2 / t = t * a ^ 2 - 2 * a * ρ + 1/t * ρ ^ 2 := by field_simp; ring
  rw [h3] at h2
  nlinarith

/-- **Comparison** of two histograms with short bins, when the criterion of the first is at most
that of the second plus τ. The least squares term is bounded by k · loss + Q. -/
theorem compare_core (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    {δ δ₀ τ t V k Q z : ℝ} (hw : 0 ≤ w) (hD : ErrBound f X w D) (hD2 : MemLp D 2 unitVol)
    (hV : ∫ x in (0:ℝ)..1, D x ^ 2 ≤ V) (hδ : 0 ≤ δ) (hδ₀ : δ * k ≤ δ₀) (hδ₁ : 0 ≤ δ₀) (ht : 0 < t)
    (htδ : t + δ₀ ≤ 1/2) (hτ : 0 ≤ τ) (hQ : 0 ≤ Q) (hB : Short w B) (hC : Short w C)
    (hfit : highEnergy m (histogram X B) + δ * score X B ≤
      highEnergy m (histogram X C) + δ * score X C + τ)
    (g1 : -(k * histLoss f X B + Q) ≤ score X B + z)
    (g2 : score X C + z ≤ k * histLoss f X C + Q) :
    histLoss f X B ≤ (1 + 4 * (t + δ₀)) * histLoss f X C + 6 / t * lowErr f X m w V +
      4 * (δ * Q) + 2 * τ := by
  obtain ⟨ρ, r0, r1, r2, -⟩ := energy_close h hn hX hB hD hD2 hw hV m
  obtain ⟨σ, s0, s1, -, s2⟩ := energy_close h hn hX hC hD hD2 hw hV m
  have hb := histLoss_nonneg f X B
  have hc := histLoss_nonneg f X C
  have k1 := sq_low (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) r0 ht (by linarith) r2
  have k2 := sq_up (Real.sqrt_nonneg _) ht s2
  have hE (A : Bins) : 0 ≤ highEnergy m (histogram X A) := sqDist_nonneg _ _
  rw [Real.sq_sqrt hb, Real.sq_sqrt (hE B)] at k1
  rw [Real.sq_sqrt hc, Real.sq_sqrt (hE C)] at k2
  set a := histLoss f X B
  set c := histLoss f X C
  set R := lowErr f X m w V
  have hR : 0 ≤ R := (sq_nonneg ρ).trans r1
  have g3 := mul_le_mul_of_nonneg_left g1 hδ
  have g4 := mul_le_mul_of_nonneg_left g2 hδ
  have k3 : ρ ^ 2 / t ≤ 1/t * R := by rw [div_eq_mul_one_div, mul_comm]; gcongr
  have k4 : (1 + 1/t) * σ ^ 2 ≤ (1 + 1/t) * R := by gcongr
  have k5 : R ≤ 1/t * R := le_mul_of_one_le_left hR ((one_le_div ht).mpr (by linarith))
  have d1 : δ * (k * a) ≤ δ₀ * a := by rw [← mul_assoc]; gcongr
  have d2 : δ * (k * c) ≤ δ₀ * c := by rw [← mul_assoc]; gcongr
  have main2 : (1 - (t + δ₀)) * a ≤ (1 + (t + δ₀)) * c + (3 * (1/t * R) + 2 * (δ * Q) + τ) := by
    nlinarith
  set x := t + δ₀
  have hx : 0 ≤ x := by simp only [x]; linarith
  have hE : 0 ≤ 3 * (1/t * R) + 2 * (δ * Q) + τ := by positivity
  set E := 3 * (1/t * R) + 2 * (δ * Q) + τ
  have main3 : a ≤ (1 + 4 * x) * c + 2 * E := by
    have h1 : (1 + x) * c + E ≤ (1 - x) * ((1 + 4 * x) * c + 2 * E) := by
      nlinarith [mul_nonneg (mul_nonneg hx hc) (sub_nonneg.mpr htδ),
        mul_nonneg hE (sub_nonneg.mpr htδ)]
    exact le_of_mul_le_mul_left (main2.trans h1) (by linarith)
  refine main3.trans_eq ?_
  simp only [E]; ring

/-- **Comparison** of a fit with any other histogram with short bins. Here δ ≤ δ₀, t + δ₀ ≤ 1/2. -/
theorem fit_compare (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {δ δ₀ τ t V : ℝ}
    (hw : 0 ≤ w) (hD : ErrBound f X w D) (hD2 : MemLp D 2 unitVol)
    (hV : ∫ x in (0:ℝ)..1, D x ^ 2 ≤ V) (hδ : 0 ≤ δ) (hδ₀ : δ ≤ δ₀) (ht : 0 < t)
    (htδ : t + δ₀ ≤ 1/2) (hτ : 0 ≤ τ) (hB : WeightFit X w m δ τ B) (hC : Short w C) :
    histLoss f X B ≤ (1 + 4 * (t + δ₀)) * histLoss f X C + 6 / t * lowErr f X m w V +
      8 * (δ * (2 * ∫ x in (0:ℝ)..1, |deriv f x| * D x)) + 2 * τ := by
  have g1 := (abs_le.mp (score_bounds h hX hB.1 hD hD2)).1
  have g2 := (abs_le.mp (score_bounds h hX hC hD hD2)).2
  have hq : 0 ≤ 2 * ∫ x in (0:ℝ)..1, |deriv f x| * D x := by
    refine mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_)
    exact mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans
      (hD x x x hx.1 le_rfl hx.2 (by simpa using hw) (by simpa using hw)))
  refine (compare_core h hn hX hw hD hD2 hV hδ (k := 1) (by linarith) (hδ.trans hδ₀) ht htδ hτ
    (mul_nonneg zero_le_two hq) hB.1 hC (hB.2 C hC) (by rwa [one_mul]) (by rwa [one_mul])).trans_eq ?_
  ring

end OracleCount.FrequencyRule
