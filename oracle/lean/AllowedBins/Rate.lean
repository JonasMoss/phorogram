module
public import Penalised.Comparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The log variation V of a partition and a function whose integral is at most 1/τ + 3D + 2V. -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open scoped Classical

/-- The bins that end where e starts. There is at most one. -/
def before (B : Bins) (e : ℝ × ℝ) : Bins := B.filter fun g => g.2 = e.1
/-- The bins that start where e ends. There is at most one. -/
def after (B : Bins) (e : ℝ × ℝ) : Bins := B.filter fun g => g.1 = e.2

/-- The log variation: the sum of |log(h'/h)| over all pairs of neighbouring bins, where h and h'
are the two widths. -/
def variation (B : Bins) : ℝ :=
  ∑ e ∈ B, ∑ g ∈ after B e, |log ((g.2-g.1)/(e.2-e.1))|

def local_ (B : Bins) (e : ℝ × ℝ) (x : ℝ) : ℝ :=
  1/(e.2-e.1) + ∑ g ∈ before B e, 1/((g.2-g.1)+(x-e.1)) + ∑ g ∈ after B e, 1/((g.2-g.1)+(e.2-x))

def rate (B : Bins) (τ x : ℝ) : ℝ := 1/τ + ∑ e ∈ B, (Ico e.1 e.2).indicator (local_ B e) x

variable {B : Bins} {τ : ℝ} {e : ℝ × ℝ}

theorem variation_nonneg (B : Bins) : 0 ≤ variation B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem variation_swap (B : Bins) :
    variation B = ∑ e ∈ B, ∑ g ∈ before B e, |log ((e.2-e.1)/(g.2-g.1))| := by
  unfold variation before after
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [eq_comm]

theorem local_nonneg (hB : FreePartition B) (he : e ∈ B) {x : ℝ} (hx : x ∈ Icc e.1 e.2) :
    0 ≤ local_ B e x := by
  have h0 := sub_pos.2 (hB.proper e he).2.1
  refine add_nonneg (add_nonneg (by positivity) ?_) ?_ <;>
  · refine Finset.sum_nonneg fun g hg => ?_
    have := (hB.proper g (Finset.mem_filter.1 hg).1).2.1
    have := hx.1
    have := hx.2
    exact div_nonneg zero_le_one (by linarith)

theorem rate_eq (hB : FreePartition B) (he : e ∈ B) {x : ℝ} (hx : x ∈ Ico e.1 e.2) :
    rate B τ x = 1/τ + local_ B e x := by
  rw [rate, Finset.sum_eq_single e, indicator_of_mem hx]
  · exact fun g hg hge => indicator_of_notMem (fun h => disjoint_left.1 (hB.disjoint hg he hge) h hx) _
  · exact fun h => (h he).elim

theorem rate_nonneg (hB : FreePartition B) (hτ : 0 < τ) (x : ℝ) : 0 ≤ rate B τ x :=
  add_nonneg (by positivity) (Finset.sum_nonneg fun e he => by
    by_cases hx : x ∈ Ico e.1 e.2
    · rw [indicator_of_mem hx]; exact local_nonneg hB he (Ico_subset_Icc_self hx)
    · rw [indicator_of_notMem hx])

theorem card_before (hB : FreePartition B) (e : ℝ × ℝ) : (before B e).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
  have := (hB.proper a a1).2.1
  have := (hB.proper b b1).2.1
  rcases hB.sep a a1 b b1 with h | h | h
  · exact h
  · linarith
  · linarith

theorem card_after (hB : FreePartition B) (e : ℝ × ℝ) : (after B e).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
  have := (hB.proper a a1).2.1
  have := (hB.proper b b1).2.1
  rcases hB.sep a a1 b b1 with h | h | h
  · exact h
  · linarith
  · linarith

private theorem log_bound {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    log ((u+v)/u) ≤ 1 + |log (v/u)| := by
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
  have hd : 0 < v/u := div_pos hv hu
  have he : (u+v)/u = 1 + v/u := by field_simp
  rw [he]
  rcases le_total (v/u) 1 with h | h
  · refine (log_le_log (by positivity) (show 1+v/u ≤ 2 by linarith)).trans ?_
    linarith [abs_nonneg (log (v/u))]
  · refine (log_le_log (by positivity) (show 1+v/u ≤ 2*(v/u) by linarith)).trans ?_
    rw [log_mul two_ne_zero hd.ne']
    linarith [le_abs_self (log (v/u))]

theorem local_integral (hB : FreePartition B) (he : e ∈ B) :
    IntervalIntegrable (local_ B e) volume e.1 e.2 ∧ ∫ x in e.1..e.2, local_ B e x ≤
      3 + ∑ g ∈ before B e, |log ((e.2-e.1)/(g.2-g.1))| +
        ∑ g ∈ after B e, |log ((g.2-g.1)/(e.2-e.1))| := by
  have h0 := sub_pos.2 (hB.proper e he).2.1
  have hle := (hB.proper e he).2.1.le
  have w (g) (hg : g ∈ B) : 0 < g.2-g.1 := sub_pos.2 (hB.proper g hg).2.1
  have c1 (g) (hg : g ∈ before B e) :
      ContinuousOn (fun x => 1/((g.2-g.1)+(x-e.1))) (uIcc e.1 e.2) := by
    rw [uIcc_of_le hle]
    refine continuousOn_const.div (by fun_prop) fun x hx => ?_
    have := w g (Finset.mem_filter.1 hg).1
    linarith [hx.1]
  have c2 (g) (hg : g ∈ after B e) :
      ContinuousOn (fun x => 1/((g.2-g.1)+(e.2-x))) (uIcc e.1 e.2) := by
    rw [uIcc_of_le hle]
    refine continuousOn_const.div (by fun_prop) fun x hx => ?_
    have := w g (Finset.mem_filter.1 hg).1
    linarith [hx.2]
  have i1 : IntervalIntegrable (fun x => ∑ g ∈ before B e, 1/((g.2-g.1)+(x-e.1))) volume e.1 e.2 :=
    (continuousOn_finsetSum _ c1).intervalIntegrable
  have i2 : IntervalIntegrable (fun x => ∑ g ∈ after B e, 1/((g.2-g.1)+(e.2-x))) volume e.1 e.2 :=
    (continuousOn_finsetSum _ c2).intervalIntegrable
  have i0 : IntervalIntegrable (fun _ => 1/(e.2-e.1)) volume e.1 e.2 := intervalIntegrable_const
  have v1 (g) (hg : g ∈ before B e) : ∫ x in e.1..e.2, 1/((g.2-g.1)+(x-e.1)) ≤
      1 + |log ((e.2-e.1)/(g.2-g.1))| := by
    have hg := w g (Finset.mem_filter.1 hg).1
    have : ∫ x in e.1..e.2, 1/((g.2-g.1)+(x-e.1)) = log (((g.2-g.1)+(e.2-e.1))/(g.2-g.1)) := by
      have h := intervalIntegral.integral_comp_add_right (a := e.1) (b := e.2)
        (fun x : ℝ => 1/x) (g.2-g.1-e.1)
      rw [integral_one_div_of_pos (by linarith) (by linarith)] at h
      convert h using 2
      · funext x; congr 1; ring
      · congr 1 <;> ring
    rw [this]
    exact log_bound hg h0
  have v2 (g) (hg : g ∈ after B e) : ∫ x in e.1..e.2, 1/((g.2-g.1)+(e.2-x)) ≤
      1 + |log ((g.2-g.1)/(e.2-e.1))| := by
    have hg := w g (Finset.mem_filter.1 hg).1
    have : ∫ x in e.1..e.2, 1/((g.2-g.1)+(e.2-x)) = log (((g.2-g.1)+(e.2-e.1))/(g.2-g.1)) := by
      have h := intervalIntegral.integral_comp_sub_left (a := e.1) (b := e.2)
        (fun x : ℝ => 1/x) (g.2-g.1+e.2)
      rw [integral_one_div_of_pos (by linarith) (by linarith)] at h
      convert h using 2
      · funext x; congr 1; ring
      · congr 1 <;> ring
    rw [this, ← abs_neg, ← log_inv, inv_div]
    exact log_bound hg h0
  refine ⟨(i0.add i1).add i2, ?_⟩
  unfold local_
  rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
    intervalIntegral.integral_const, smul_eq_mul, mul_one_div_cancel h0.ne',
    intervalIntegral.integral_finsetSum fun g hg => (c1 g hg).intervalIntegrable,
    intervalIntegral.integral_finsetSum fun g hg => (c2 g hg).intervalIntegrable]
  have a1 := Finset.sum_le_sum v1
  have a2 := Finset.sum_le_sum v2
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at a1 a2
  have b1 : ((before B e).card:ℝ) ≤ 1 := by exact_mod_cast card_before hB e
  have b2 : ((after B e).card:ℝ) ≤ 1 := by exact_mod_cast card_after hB e
  linarith

private theorem ind (F : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hF : IntervalIntegrable F volume a b) :
    IntervalIntegrable ((Ico a b).indicator F) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, (Ico a b).indicator F x = ∫ x in a..b, F x := by
  have h1 : (Ico a b).indicator F =ᵐ[volume] (Ioc a b).indicator F :=
    indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Ioc
  have h2 : Ioc a b ⊆ Ioc 0 1 := Ioc_subset_Ioc ha hb
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (((integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hF)).congr h1.symm).integrableOn
  · rw [intervalIntegral.integral_congr_ae (g := (Ioc a b).indicator F) (h1.mono fun x h _ => h),
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab.le,
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 h2]

theorem rate_integral (hB : FreePartition B) (τ : ℝ) :
    IntervalIntegrable (rate B τ) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, rate B τ x ≤ 1/τ + 3*B.card + 2*variation B := by
  have h1 (e) (he : e ∈ B) := ind (local_ B e) (hB.proper e he).1 (hB.proper e he).2.1
    (hB.proper e he).2.2 (local_integral hB he).1
  have i1 : IntervalIntegrable (fun x => ∑ e ∈ B, (Ico e.1 e.2).indicator (local_ B e) x) volume 0 1 := by
    convert IntervalIntegrable.sum B fun e he => (h1 e he).1 using 1
    funext x; simp
  refine ⟨intervalIntegrable_const.add i1, ?_⟩
  unfold rate
  rw [intervalIntegral.integral_add intervalIntegrable_const i1, intervalIntegral.integral_const,
    intervalIntegral.integral_finsetSum fun e he => (h1 e he).1,
    Finset.sum_congr rfl fun e he => (h1 e he).2]
  have h2 := Finset.sum_le_sum fun e he => (local_integral hB he).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← variation_swap, ← variation] at h2
  simp only [sub_zero, one_smul]
  linarith

end OracleCount.AllowedBins
