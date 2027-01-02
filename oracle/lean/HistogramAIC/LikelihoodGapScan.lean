module
public import HistogramAIC.LikelihoodGapSum
import Mathlib.Tactic

/-! A simultaneous scan for the observed minus population log score.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
open Rate

variable {n K : ℕ} {X : Sample n} {l r J : ℝ}

theorem observed_integral (X : Sample n) {g G : ℝ → ℝ}
    (hi : IntegrableOn g (Ioc l r) volume)
    (hg : ∀ x ∈ Ioc l r, (∫ t in Ioc x r, g t) = G r-G x) :
    IntegrableOn (fun t => opened X l t * g t) (Ioc l r) volume ∧
    (∑ i, if X i ∈ Ioc l r then G r-G (X i) else 0) =
      ∫ t in Ioc l r, opened X l t * g t := by
  let f := fun (i : Fin n) => if X i ∈ Ioc l r then (Ioi (X i)).indicator g else 0
  have hf (i) : IntegrableOn (f i) (Ioc l r) volume := by
    unfold f
    split
    · exact hi.indicator measurableSet_Ioi
    exact integrable_zero _ _ _
  have he (i) : ∫ t in Ioc l r, f i t =
      if X i ∈ Ioc l r then G r-G (X i) else 0 := by
    unfold f
    split
    · rename_i hx
      rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        inter_comm,Ioc_inter_Ioi,max_eq_right hx.1.le,hg _ hx]
    simp
  have eq : EqOn (fun t => ∑ i, f i t) (fun t => opened X l t * g t) (Ioc l r) := by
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

theorem observed_prefix (X : Sample n) (hl : 0 ≤ l) :
    IntegrableOn (fun t => opened X l t * invD t) (Ioc l r) volume ∧
    (∑ i, if X i ∈ Ioc l r then log (density r)-log (density (X i)) else 0) =
      ∫ t in Ioc l r, opened X l t * invD t := by
  exact observed_integral X (G:=fun x => log (density x))
    ((inv_cont hl).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun _ hx => log_int (hl.trans hx.1.le) hx.2)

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

omit [NeZero n] in
theorem Chain.seg {s : ℝ} {a : List (ℝ × ℝ)} (p : Chain X K l r k s a) :
    Seg X (cap X K) (gain X) l r k s := by
  induction p with
  | single e c => exact .single e c
  | cons e c o _ ih => exact .cons e c o ih

/-- Price the retained paths, keeping the split gap as the target for the motions. -/
theorem paired_price (g : Good X L R k K C h H) (ready : Pair.Ready X W)
    {D : BlocksAt n} {P δ e B : ℝ}
    (br : (menu X (2*K) L R).Bracket D.mesh (↑(k+1:ℕ)) B δ)
    (base : ∀ q ∈ D.mesh, D.base X q = (menu X (2*K) L R).W q ∧ 0 ≤ q ∧ q ≤ P)
    (budget : 3*(m:ℝ)*C + 3*C*(B+m) + 9*m*C + P*m + δ*((↑(m+1:ℕ))*B) ≤ D.step*e)
    (price : P*m ≤ D.step*e) :
    ∃ (q : Fin (m+1) → ℕ) (a : Fin (m+1) → List (ℝ × ℝ)),
      (∀ i, Chain X (2*K) (L i) (R i) (q i) (tally (a i) (gain X)) (a i)) ∧
      (∑ i, q i) + m = k+1 ∧
      train k X ≤ (∑ i, tally (a i) (gain X)) + 9*m*C ∧
      |gap k X - ∑ i, tally (a i) (binGap X)| ≤ 9*m*gapBound n (2*K) (scanLevel n) ∧
      (∃ p ∈ D.mesh, (menu X (2*K) L R).W p ≤
        (∑ i, tally (a i) (gain X))-p*(↑(∑ i, q i : ℕ))+D.step*e) ∧
      (Motion D X k e (∑ i, tally (a i) (gain X)) (↑(∑ i, q i : ℕ)) → D.Local X k e) := by
  obtain ⟨q,a,ps,hq,hv,hg⟩ := paired_scan g ready
  exact ⟨q,a,ps,hq,hv,hg,g.price_paths (fun i => (ps i).seg) hq hv br base budget price⟩


open PoissonGrid

/-- Only the selected chains need satisfy the width, clipping and slope estimates. -/
theorem Moves.paired_local (D : Moves n m)
    (g : Good X (start (m:=m)) stop k K C h H) (ready : Pair.Ready X W)
    {P δ e B : ℝ}
    (br : (menu X (2*K) (start (m:=m)) stop).Bracket D.mesh (↑(k+1:ℕ)) B δ)
    (base : ∀ p ∈ D.mesh, B*(C+|p|) ≤ D.B ∧ 0 ≤ p ∧ p ≤ P)
    (budget : 3*(m:ℝ)*C + 3*C*(B+m) + 9*m*C + P*m + δ*((↑(m+1:ℕ))*B) ≤ D.step*e)
    (price : P*m ≤ D.step*e) :
    ∃ (q : Fin (m+1) → ℕ) (a : Fin (m+1) → List (ℝ × ℝ)),
      (∀ i, Chain X (2*K) (start i) (stop i) (q i) (tally (a i) (gain X)) (a i)) ∧
      (∑ i, q i) + m = k+1 ∧
      train k X ≤ (∑ i, tally (a i) (gain X)) + 9*m*C ∧
      (∃ p ∈ D.mesh, (menu X (2*K) (start (m:=m)) stop).W p ≤
        (∑ i, tally (a i) (gain X))-p*(↑(∑ i, q i : ℕ))+D.step*e) ∧
      (∀ v : Fin 2 → Fin (m+1) → Map,
        (∀ d i x, D.localMap X d i 0 x = x) →
        (∀ t ∈ Icc (-D.step) D.step, ∀ d i, StrictMono (D.localMap X d i t)) →
        (∀ t ∈ Icc (-D.step) D.step, ∀ d i, D.localMap X d i t (start i) = start i) →
        (∀ t ∈ Icc (-D.step) D.step, ∀ d i, D.localMap X d i t (stop i) = stop i) →
        (∀ t ∈ Icc (-D.step) D.step, ∀ d i, ∀ x ∈ Icc (start i) (stop i),
          HasDerivAt (fun w => D.localMap X d i w x) (v d i t x) t) →
        (∀ t ∈ Icc (-D.step) D.step, ∀ d i, ∀ b ∈ a i,
          1/(n:ℝ) ≤ D.localMap X d i t b.2 - D.localMap X d i t b.1) →
        (∀ t ∈ Icc (-D.step) D.step, ∀ d i,
          sumOn (a i) (reward X (D.localMap X d i)) t - (D.blocks (2*K)).price k * q i ≤ D.B) →
        (∀ t ∈ Icc (-D.step) D.step,
          |sum a (fun d i => slope X (D.localMap X d i) (v d i)) t - ∑ i, tally (a i) (binGap X)| +
            9*m*gapBound n (2*K) (scanLevel n) ≤ e) →
        (D.blocks (2*K)).Local X k e) := by
  have clip (p : ℝ) (hp : p ∈ D.mesh) (i : Fin (m+1)) :
      |bestValue (2*K) p i X| ≤ D.B :=
    (bracket_bound g.nonneg (fun e c => g.scan e (.inl (by unfold cap at *; omega)))
      br hp i).trans (base p hp).1
  obtain ⟨q,a,ps,hq,hv,hg,near,finish⟩ := paired_price (D:=D.blocks (2*K)) g ready br
    (fun p hp => ⟨D.base _ _ _ (clip p hp),(base p hp).2⟩) budget price
  refine ⟨q,a,ps,hq,hv,near,?_⟩
  intro v hz hm hl hr hd hw hb he
  apply finish
  apply D.test ps hz hm hl hr hd hw hb
  intro t ht
  have ha := he t ht
  exact (abs_sub_le _ (∑ i, tally (a i) (binGap X)) _).trans
    ((add_le_add le_rfl ((abs_sub_comm _ _).le.trans hg)).trans ha)

open Filter Pair

/-- The scheduled split consumes a vanishing fraction of the count scale. -/
theorem split_small (hW : 1 ≤ W) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      9*joins n*gapBound n (2*trialCap n (Pair.cell n W)) (scanLevel n) ≤ ε*scale n := by
  let A := 900000*W^3 + 10000000
  have hw : 0 < W := by linarith
  have ha : 0 < A := by unfold A; positivity
  have grow := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ) < 2/25 by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (div_pos he ha)
  have top : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow,geometry hW,top.eventually_ge_atTop 508,scale_top.eventually_ge_atTop 0]
    with n hg g hl hs
  have hn := g.sample
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl' : 0 < log n := by linarith
  have ht : 0 < (n:ℝ)^(2/25:ℝ) := by positivity
  have hg' : (log n)^2 ≤ ε/A * (n:ℝ)^(2/25:ℝ) := by
    simp only [Function.comp_apply, Real.norm_of_nonneg ht.le] at hg
    simpa only [Function.comp_apply,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast,
      Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (sq_nonneg (log n))] using hg
  let K := 2*trialCap n (Pair.cell n W)
  have hj := scanLevel_pos (show 0 < n by omega)
  have hu : scanLevel n ≤ 12*log n := by
    unfold scanLevel
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 507)]
  have hc : Pair.cost n K ≤ 100000 * W^3 * log n := by
    have h := (g.bin_costs hl le_rfl g.pos.le).1
    have hw' := cell_cube hn W
    unfold Pair.center at hw'
    linarith [mul_nonneg (pow_nonneg hw.le 3) hl'.le]
  have hb : 9*gapBound n K (scanLevel n) ≤ A*(log n)^2 := by
    have hd : 0 ≤ Rate.err K (scanLevel n) := by unfold Rate.err; positivity
    have hf : 0 ≤ spanBound n K (scanLevel n) := by unfold spanBound; positivity
    unfold Pair.cost rewardBound at hc
    unfold gapBound A
    linarith [sq_nonneg (log n),mul_nonneg hd hf,show 0 ≤ (n:ℝ)*spanBound n K (scanLevel n)^3 by positivity,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < 100*scanLevel n)) hj.le,
      pow_le_pow_left₀ hj.le hu 2,
      mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith : 1 ≤ log n) (by decide : (2:ℕ) ≠ 0))
        (pow_nonneg hw.le 3)]
  have hq : (joins n:ℝ) ≤ scale n / (n:ℝ)^(2/25:ℝ) := Nat.floor_le (div_nonneg hs ht.le)
  calc
    _ = (joins n:ℝ)*(9*gapBound n K (scanLevel n)) := by ring
    _ ≤ (scale n / (n:ℝ)^(2/25:ℝ)) * (A * (ε/A * (n:ℝ)^(2/25:ℝ))) :=
      (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hg' ha.le))
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hq (by positivity))
    _ = _ := by field_simp

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
