module
public import HistogramAIC.LikelihoodGapSum
import Mathlib.Tactic

/-! A simultaneous scan for the observed minus population log score.
See oracle/notes/likelihood-count.md, "Histogram block paths in Lean". -/
open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
open Rate

variable {n K : ℕ} {X : Sample n} {l r J : ℝ}

theorem observed_prefix (X : Sample n) (hl : 0 ≤ l) :
    IntegrableOn (fun t => opened X l t * invD t) (Ioc l r) volume ∧
    (∑ i, if X i ∈ Ioc l r then log (density r)-log (density (X i)) else 0) =
      ∫ t in Ioc l r, opened X l t * invD t := by
  let f := fun (i : Fin n) => if X i ∈ Ioc l r then (Ioi (X i)).indicator invD else 0
  have hi : IntegrableOn invD (Ioc l r) volume :=
    (inv_cont hl).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf (i) : IntegrableOn (f i) (Ioc l r) volume := by
    unfold f
    split
    · exact hi.indicator measurableSet_Ioi
    exact integrable_zero _ _ _
  have he (i) : ∫ t in Ioc l r, f i t =
      if X i ∈ Ioc l r then log (density r)-log (density (X i)) else 0 := by
    unfold f
    split
    · rename_i hx
      rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        inter_comm,Ioc_inter_Ioi,max_eq_right hx.1.le,log_int (hl.trans hx.1.le) hx.2]
    simp
  have eq : EqOn (fun t => ∑ i, f i t) (fun t => opened X l t * invD t) (Ioc l r) := by
    intro t hx
    dsimp only
    rw [opened,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    simp only [ite_apply,Set.indicator,mem_Ioc,mem_Ioo,mem_Ioi,Pi.zero_apply]
    have := hx.2
    split_ifs <;> first | ring1 | grind
  constructor
  · exact (integrable_finsetSum Finset.univ (fun i _ => hf i)).congr (ae_restrict_of_forall_mem measurableSet_Ioc (fun _ hx => eq hx))
  rw [← setIntegral_congr_fun measurableSet_Ioc eq,integral_finsetSum _ (fun i _ => hf i)]
  simp_rw [he]

theorem population_prefix (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) {g : ℝ} (hg : 0 < g) :
    (∫ x in Ioc l r, log (g / density x) ∂linearLaw) =
      trend l r * log (g / density r) + ∫ t in Ioc l r, trend l t * invD t := by
  have hd : Continuous density := by unfold density; fun_prop
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=trend l) (v:=fun x => log (density x)-log g) (u':=density) (v':=invD)
    (a:=l) (b:=r) (fun x _ => (hasDerivAt_cdf x).sub_const _)
    (fun x hx => (log_deriv (hl.trans (by rw [uIcc_of_le h] at hx; exact hx.1))).sub_const _)
    (hd.intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h]; exact inv_cont hl))
  rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    show trend l l = 0 by simp [trend],zero_mul] at he
  let f := fun x => log (g / density x)
  have eq : (fun x => density x * (Ioc l r).indicator f x) =
      (Ioc l r).indicator (fun x => -(density x*(log (density x)-log g))) := by
    ext x
    by_cases hx : x ∈ Ioc l r
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      unfold f
      rw [log_div hg.ne' (by unfold density; linarith [hx.1])]
      ring
    simp [indicator_of_notMem hx]
  rw [← integral_indicator measurableSet_Ioc,integrate_linear,eq,
    integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hl hr),integral_neg,
    log_div hg.ne' (by unfold density; linarith)]
  linarith

theorem gap_prefix (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1) :
    binGap X l r =
      ((binCount X l r:ℝ)-mass n l r)*log (Trade.ht X l r / density r) +
      ∫ t in Ioc l r, (opened X l t - n*trend l t)*invD t := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hk : 0 < (binCount X l r:ℝ) := by exact_mod_cast (show 0 < binCount X l r from e.count)
  have hw := sub_pos.mpr e.lt
  have hg : 0 < Trade.ht X l r := by unfold Trade.ht; positivity
  have hh : 0 < density r := by unfold density; linarith
  have hs : (∑ i, if X i ∈ Ioc l r then log (Trade.ht X l r / density (X i)) else 0) =
      (binCount X l r:ℝ)*log (Trade.ht X l r / density r) +
      ∑ i, if X i ∈ Ioc l r then log (density r)-log (density (X i)) else 0 := by
    unfold binCount
    push_cast
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rename_i hi
      rw [log_div hg.ne' hh.ne',log_div hg.ne' (by unfold density; linarith [hi.1])]
      ring
    simp
  have ht : IntegrableOn (fun t => trend l t * invD t) (Ioc l r) volume :=
    ((show Continuous (trend l) by unfold trend; fun_prop).continuousOn.mul
      (inv_cont hl)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨hi,he⟩ := observed_prefix X hl
  unfold binGap
  dsimp only
  rw [hs,he,population_prefix hl e.lt.le hr hg]
  simp_rw [sub_mul (opened X l _),mul_assoc (n:ℝ) (trend l _) (invD _)]
  rw [integral_sub hi (ht.const_mul _),integral_const_mul]
  change _ = ((binCount X l r:ℝ)-n*trend l r)*_ + _
  ring

private theorem log_step {u v a : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hh : a ≤ v) : a*(log u-log v) ≤ |u-v| := by
  have h := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne',le_sub_iff_add_le,le_div_iff₀ hv] at h
  rcases le_total (log u) (log v) with h'|h'
  · exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr h')).trans (abs_nonneg _)
  linarith [le_abs_self (u-v),mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h')]

/-- No lower bound proportional to the expected count is needed. -/
theorem leading_scan {k y : ℝ} (hk : 1 ≤ k) (hy : 1/2 ≤ y)
    (hj : 1 ≤ J) (hd : dev k y ≤ J) :
    |(y-k)*log (y/k)| ≤ 20*J*(1+log (100*J)) := by
  have hk' : 0 < k := by linarith
  have hy' : 0 < y := by linarith
  have hj' : 0 < J := by linarith
  have hlog := log_nonneg (by linarith : 1 ≤ 100*J)
  have he := dev_error hk'.le hy' le_rfl hj'.le hd
  rw [abs_sub_comm] at he
  have hs : (√J*√k)^2 = J*k := by rw [mul_pow,sq_sqrt hj'.le,sq_sqrt hk'.le]
  rw [abs_mul]
  by_cases h : k ≤ 36*J
  · have h1 : √J*√k ≤ 6*J := by nlinarith
    have h2 : |y-k| ≤ 13*J := by linarith
    have h3 : |log (y/k)| ≤ log (100*J) := by
      apply abs_le.mpr
      constructor
      · rw [neg_le,← log_inv,inv_div]
        exact log_le_log (by positivity) ((div_le_iff₀ hy').mpr (by nlinarith))
      exact log_le_log (by positivity) ((div_le_iff₀ hk').mpr (by nlinarith [le_abs_self (y-k)]))
    linarith [mul_le_mul h2 h3 (abs_nonneg _) (by positivity),mul_nonneg hj'.le hlog]
  have h1 : 6*(√J*√k) ≤ k := by nlinarith
  have h2 : J ≤ √J*√k := by nlinarith [show 0 < √J*√k by positivity]
  have h3 : (|y-k|)^2 ≤ 9*(J*k) := by nlinarith [abs_nonneg (y-k)]
  have h4 : k/2 ≤ y := by linarith [neg_le_abs (y-k)]
  have h5 : k/2*|log (y/k)| ≤ |y-k| := by
    rw [log_div hy'.ne' hk'.ne',← abs_of_pos (half_pos hk'),← abs_mul]
    apply abs_le.mpr
    constructor
    · have hb := log_step hk' hy' (half_pos hk').le h4
      rw [abs_sub_comm] at hb
      linarith
    exact log_step hy' hk' (half_pos hk').le (by linarith)
  have h6 : |y-k| * |log (y/k)| ≤ 18*J := by
    apply le_of_mul_le_mul_left _ hk'
    linarith [mul_le_mul_of_nonneg_left h5 (abs_nonneg (y-k))]
  linarith [mul_nonneg hj'.le hlog]

def gapBound (n K : ℕ) (J : ℝ) :=
  20*J*(1+log (100*J)) + 3*Rate.err K J * spanBound n K J

theorem scan_gap (s : Scan X K J) (reg : Regular X) (hj : 1 ≤ J)
    (hl : 0 ≤ l) (hr : r ≤ 1) (e : Bin X l r) (c : cap X K l r) :
    |binGap X l r| ≤ gapBound n K J := by
  have hj' : 0 ≤ J := by linarith
  have hd : 0 ≤ Rate.err K J := by unfold Rate.err; positivity
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hx := s hl hr e.width c
  have hw := sub_pos.mpr e.lt
  have ht : (r-l)/2 ≤ trend l r := by unfold trend cdf; nlinarith
  have hy : 1/2 ≤ mass n l r := by
    change 1/2 ≤ (n:ℝ)*trend l r
    linarith [(div_le_iff₀ hn).mp e.width,mul_le_mul_of_nonneg_left ht hn.le]
  have hc : (binCount X l r:ℝ) ≤ K := by exact_mod_cast (show binCount X l r ≤ K from c)
  have hk : 1 ≤ (binCount X l r:ℝ) := by exact_mod_cast (show 1 ≤ binCount X l r from e.count)
  have ha : |(binCount X l r:ℝ) - mass n l r| ≤ Rate.err K J :=
    (dev_error (Nat.cast_nonneg _) (by linarith : 0 < mass n l r) hc hj' hx).trans
      (by unfold Rate.err; linarith)
  have hb : r-l ≤ spanBound n K J := by
    unfold spanBound
    rw [le_div_iff₀ hn]
    change |(binCount X l r:ℝ) - n*trend l r| ≤ Rate.err K J at ha
    linarith [(abs_le.mp ha).1,mul_le_mul_of_nonneg_left ht hn.le]
  have hi := norm_integral_le_of_norm_le_const (μ:=volume.restrict (Ioc l r))
    (f:=fun t => (opened X l t - n*trend l t)*invD t) (C:=Rate.err K J*2) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
      rw [Real.norm_eq_abs,abs_mul]
      apply mul_le_mul (s.prefix reg hj' hl hr e c t ht') _ (abs_nonneg _) hd
      have ht0 : 0 < t := hl.trans_lt ht'.1
      unfold invD density
      rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
      linarith)
  rw [Real.norm_eq_abs,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal hw.le] at hi
  have he := mul_le_mul ha (log_bound e hl (show r ∈ Ioc l r from ⟨e.lt,le_rfl⟩))
    (abs_nonneg _) hd
  rw [← abs_mul] at he
  have h0 := leading_scan hk hy hj hx
  rw [gap_prefix e hl hr]
  unfold gapBound
  unfold rate at he
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp h0).1,
    (abs_le.mp h0).2,(abs_le.mp hi).1,(abs_le.mp hi).2,mul_le_mul_of_nonneg_left hb hd]

variable {m k : ℕ} [NeZero n] {L R : Fin (m+1) → ℝ} {C h H W : ℝ}

theorem paired_scan (g : Good X L R k K C h H) (ready : Pair.Ready X W) :
    ∃ (q : Fin (m+1) → ℕ) (a : Fin (m+1) → List (ℝ × ℝ)),
      (∀ i, Chain X (2*K) (L i) (R i) (q i) (tally (a i) (gain X)) (a i)) ∧
      (∑ i, q i) + m = k+1 ∧
      train k X ≤ (∑ i, tally (a i) (gain X)) + 9*m*C ∧
      |gap k X - ∑ i, tally (a i) (binGap X)| ≤ 9*m*gapBound n (2*K) (scanLevel n) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hj : 1 ≤ scanLevel n := by
    unfold scanLevel
    linarith [log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 507)
      (one_le_pow₀ (n:=10) hn))]
  exact paired_split g (fun hl hr e c => scan_gap (ready.2.scan _) ready.2.regular hj hl hr e c)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
