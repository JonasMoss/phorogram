module
public import HistogramAIC.LikelihoodBroadScan
import Mathlib.Tactic

/-! Rank correction for the integrated count discrepancy.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad


open MeasureTheory Rate
variable {n : ℕ} {X : Sample n} {l r J : ℝ}

def discrepancy (X : Sample n) (l t : ℝ) := (binCount X l t:ℝ)-Rate.mass n l t

def moment (X : Sample n) (l r : ℝ) :=
  ∑ i, if X i ∈ Ioc l r then discrepancy X l (X i) else 0

theorem rank_sum (distinct : Set.InjOn X {i | X i ∈ Ioc l r}) :
    (∑ i, if X i ∈ Ioc l r then (binCount X l (X i):ℝ) else 0) =
      (binCount X l r:ℝ)*(binCount X l r+1)/2 := by
  let A := Finset.univ.filter fun i => X i ∈ Ioc l r
  let F := fun i j => if X j ≤ X i then (1:ℝ) else 0
  have mem {i} (hi : i ∈ A) : X i ∈ Ioc l r := (Finset.mem_filter.mp hi).2
  have count (i) (hi : i ∈ A) : (binCount X l (X i):ℝ) = ∑ j ∈ A, F i j := by
    unfold A F binCount
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    have := (mem hi).2
    simp only [mem_Ioc]
    split_ifs <;> grind
  have pair (i) (hi : i ∈ A) (j) (hj : j ∈ A) :
      F i j + F j i = 1 + if i = j then 1 else 0 := by
    by_cases hij : i = j
    · simp [hij,F]
    have h : X i ≠ X j := fun he => hij (distinct (mem hi) (mem hj) he)
    rcases h.lt_or_gt with ht|ht <;> simp [F,hij,ht.le,ht.not_ge]
  have eq : (∑ i ∈ A, ∑ j ∈ A, F i j) + (∑ i ∈ A, ∑ j ∈ A, F i j) =
      (A.card:ℝ)*(A.card+1) := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ A, ((A.card:ℝ)+1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_add_distrib,Finset.sum_congr rfl (pair i hi)]
        simp [Finset.sum_add_distrib,hi]
      _ = _ := by simp [mul_add]
  have ha : binCount X l r = A.card := by simp [A,binCount,Finset.sum_boole]
  rw [← Finset.sum_filter,Finset.sum_congr rfl count,ha]
  linarith

def area (X : Sample n) (l r : ℝ) :=
  ∫ t in Ioc l r, (opened X l t - n*trend l t)*density t

theorem observed_density (X : Sample n) (l r : ℝ) :
    IntegrableOn (fun t => opened X l t * density t) (Ioc l r) volume ∧
    (∑ i, if X i ∈ Ioc l r then cdf r-cdf (X i) else 0) =
      ∫ t in Ioc l r, opened X l t * density t := by
  have hd : Continuous density := by unfold density; fun_prop
  apply observed_integral X (G:=cdf) (hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  intro x hx
  rw [← intervalIntegral.integral_of_le hx.2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hasDerivAt_cdf z)
    (hd.intervalIntegrable _ _)

theorem trend_integral (h : l ≤ r) :
    (∫ t in Ioc l r, trend l t * density t) = (trend l r)^2/2 := by
  have hd : Continuous density := by unfold density; fun_prop
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=trend l) (v:=trend l) (u':=density) (v':=density)
    (a:=l) (b:=r) (fun x _ => (hasDerivAt_cdf x).sub_const _)
    (fun x _ => (hasDerivAt_cdf x).sub_const _)
    (hd.intervalIntegrable _ _) (hd.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h,
    show trend l l = 0 by simp [trend]] at he
  simp_rw [mul_comm (density _) (trend l _)] at he
  linarith

theorem moment_eq (h : l ≤ r) (distinct : Set.InjOn X {i | X i ∈ Ioc l r}) :
    moment X l r = n * area X l r + (discrepancy X l r ^ 2 + binCount X l r)/2 := by
  obtain ⟨hi,he⟩ := observed_density X l r
  have ht : IntegrableOn (fun t => trend l t * density t) (Ioc l r) volume :=
    (show Continuous (fun t => trend l t * density t) by
      unfold trend density; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have eq : moment X l r =
      (∑ i, if X i ∈ Ioc l r then (binCount X l (X i):ℝ) else 0) -
      (binCount X l r:ℝ)*Rate.mass n l r +
      n*(∑ i, if X i ∈ Ioc l r then cdf r-cdf (X i) else 0) := by
    unfold moment binCount discrepancy Rate.mass
    push_cast
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [binCount]; ring
  rw [eq,rank_sum distinct,he]
  unfold area
  simp_rw [sub_mul (opened X l _),mul_assoc (n:ℝ) (trend l _) (density _)]
  rw [integral_sub hi (ht.const_mul _),integral_const_mul,trend_integral h]
  unfold discrepancy Rate.mass trend
  ring

theorem weight_error (hl : 0 ≤ l) {t : ℝ} (ht : t ∈ Ioc l r) :
    |invD t-density t/density r^2| ≤ 8*(r-l) := by
  have ha : 1/2 ≤ density t := by unfold density; linarith [ht.1]
  have hb : 1/2 ≤ density r := by unfold density; linarith [ht.1,ht.2]
  have pa : 0 < density t := by linarith
  have pb : 0 < density r := by linarith
  have bd (z : ℝ) (hz : 1/2 ≤ z) : |(r-t)/(z*density r)| ≤ 4*(r-l) := by
    have hp : 0 < z := by linarith
    rw [abs_div,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_pos (mul_pos hp pb),
      div_le_iff₀ (mul_pos hp pb)]
    have hh := mul_le_mul hz hb (by norm_num) hp.le
    linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (ht.1.le.trans ht.2)),ht.1]
  have he : density r-density t = r-t := by unfold density; ring
  have eq : invD t-density t/density r^2 =
      (r-t)/(density t*density r)+(r-t)/(density r*density r) := by
    rw [← he]
    unfold invD
    field_simp
    ring
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add (bd _ ha) (bd _ hb)).trans_eq (by ring))

theorem gap_area (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hpref : ∀ t ∈ Ioc l r, |opened X l t - n*trend l t| ≤ J) :
    |binGap X l r - (discrepancy X l r * log (Trade.ht X l r / density r) +
      area X l r / density r^2)| ≤ 8*J*(r-l)^2 := by
  let f := fun t => opened X l t - n*trend l t
  have hi (g : ℝ → ℝ) (hg : ContinuousOn g (Icc l r))
      (ho : IntegrableOn (fun t => opened X l t*g t) (Ioc l r) volume) :
      IntegrableOn (fun t => f t*g t) (Ioc l r) volume := by
    have ht : IntegrableOn (fun t => n*trend l t*g t) (Ioc l r) volume :=
      ((show Continuous (fun t => (n:ℝ)*trend l t) by
        unfold trend; fun_prop).continuousOn.mul hg).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    simp only [f,sub_mul]
    exact ho.sub ht
  have hi₁ := hi invD (inv_cont hl) (observed_prefix X hl).1
  have hi₂ := hi density (by unfold density; fun_prop) (observed_density X l r).1
  have hj := (abs_nonneg _).trans (hpref r ⟨e.lt,le_rfl⟩)
  have hb := norm_integral_le_of_norm_le_const (μ:=volume.restrict (Ioc l r))
    (f:=fun t => f t*invD t - f t*density t/density r^2) (C:=J*(8*(r-l))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs,mul_div_assoc,← mul_sub,abs_mul]
      exact mul_le_mul (hpref t ht) (weight_error hl ht) (abs_nonneg _) hj)
  rw [Real.norm_eq_abs,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr e.lt.le),integral_sub hi₁ (hi₂.div_const _),
    integral_div] at hb
  rw [gap_prefix e hl hr]
  unfold discrepancy
  rw [add_sub_add_left_eq_sub]
  exact hb.trans_eq (by ring)

def relativeHeight (X : Sample n) (l r : ℝ) := Trade.ht X l r / density r - 1

def linearGap (X : Sample n) (l r : ℝ) :=
  discrepancy X l r * relativeHeight X l r + moment X l r / (n*density r^2)

theorem log_remainder {z : ℝ} (hz : 1/2 ≤ z) :
    |log z - (z-1)| ≤ 2*(z-1)^2 := by
  have hp : 0 < z := by linarith
  have he := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at he
  have haux : z-1 + (z⁻¹-1) = (z-1)^2/z := by field_simp; ring
  have hb : (z-1)^2/z ≤ 2*(z-1)^2 := (div_le_iff₀ hp).mpr (by
    linarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (z-1))])
  rw [abs_of_nonpos (sub_nonpos.mpr (log_le_sub_one_of_pos hp))]
  linarith

theorem moment_error (e : Bin X l r) (hl : 0 ≤ l)
    (distinct : Set.InjOn X {i | X i ∈ Ioc l r}) :
    |area X l r / density r^2 - moment X l r / (n*density r^2)| ≤
      2*(discrepancy X l r ^ 2 + binCount X l r)/n := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hd : 1/2 ≤ density r := by unfold density; linarith [e.lt]
  have hp : 0 < density r := by linarith
  let a := discrepancy X l r ^ 2 + binCount X l r
  have ha : 0 ≤ a := by unfold a; positivity
  rw [moment_eq e.lt.le distinct]
  change |area X l r / density r^2 - (n*area X l r+a/2)/(n*density r^2)| ≤ 2*a/n
  rw [show area X l r / density r^2 - (n*area X l r+a/2)/(n*density r^2) =
      -(a/(2*n*density r^2)) by field_simp; ring,abs_neg,abs_of_nonneg (by positivity)]
  have hh : 1/4 ≤ density r ^ 2 := by nlinarith
  field_simp
  linarith [mul_le_mul_of_nonneg_left hh ha]

theorem linear_gap_error (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1)
    (distinct : Set.InjOn X {i | X i ∈ Ioc l r})
    (hpref : ∀ t ∈ Ioc l r, |opened X l t - n*trend l t| ≤ J)
    (hg : 1/2 ≤ Trade.ht X l r / density r) :
    |binGap X l r - linearGap X l r| ≤
      8*J*(r-l)^2 + (|discrepancy X l r| * (2*relativeHeight X l r^2) +
        2*(discrepancy X l r ^ 2 + binCount X l r)/n) := by
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (gap_area e hl hr hpref)
  unfold linearGap
  rw [add_sub_add_comm,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (log_remainder hg) (abs_nonneg _))
    (moment_error e hl distinct)

variable {a b : ℝ} {K : ℕ} [NeZero n]

theorem Window.prefix_error (w : Window X a b J) (ha : a ≤ l) (hb : r ≤ b)
    (distinct : Set.InjOn X {i | X i ∈ Ioc l r}) (hc : binCount X l r ≤ K)
    {t : ℝ} (ht : t ∈ Ioc l r) :
    |opened X l t - n*trend l t| ≤ error K J + 1 := by
  have he : (binCount X l t:ℝ) = opened X l t + ∑ i, if X i = t then (1:ℝ) else 0 := by
    unfold binCount opened
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := ht.1
    simp only [mem_Ioc,mem_Ioo]
    split_ifs <;> grind
  have hd : |opened X l t - (binCount X l t:ℝ)| ≤ 1 := by
    rw [he]
    by_cases h : ∃ i, X i = t
    · obtain ⟨i,rfl⟩ := h
      have hh (j) : X j = X i ↔ j = i :=
        ⟨fun hj => distinct (show X j ∈ Ioc l r by rwa [hj]) ht hj,congrArg X⟩
      simp [hh]
    push Not at h
    simp [h]
  rw [count_add X ht.1.le ht.2] at hc
  have hu := w.err ha (ht.2.trans hb) ht.1.le (show binCount X l t ≤ K by omega)
  rw [abs_sub_comm] at hu
  exact (abs_sub_le _ _ _).trans ((add_le_add hd hu).trans_eq (add_comm _ _))

def heightBound (n K : ℕ) (J w : ℝ) := 2*error K J/(n*w)+w

theorem Window.relative_height (w : Window X a b J) (ha : a ≤ l) (hb : r ≤ b)
    (e : Bin X l r) (hc : binCount X l r ≤ K) :
    |relativeHeight X l r| ≤ heightBound n K J (r-l) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := sub_pos.mpr e.lt
  have hf : 1/2 ≤ density r := by unfold density; linarith [w.left,e.lt]
  have hd : 0 < density r := by linarith
  have he : relativeHeight X l r =
      (discrepancy X l r/(n*(r-l)) - (r-l)/2)/density r := by
    unfold relativeHeight discrepancy Trade.ht Rate.mass cdf
    field_simp
    unfold density
    ring
  have hx : |discrepancy X l r| ≤ error K J := by
    unfold discrepancy
    rw [abs_sub_comm]
    exact w.err ha hb e.lt.le hc
  have hj := w.level
  rw [he,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (mul_pos hn hp),abs_of_pos (half_pos hp)]
  unfold heightBound
  have hq := (abs_nonneg _).trans hx
  linarith [div_le_div_of_nonneg_right hx (mul_pos hn hp).le,
    mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*error K J/(n*(r-l))+(r-l) by positivity),
    show 2*error K J/(n*(r-l)) = 2*(error K J/(n*(r-l))) by ring]

theorem Window.linear_gap (w : Window X a b J) (ha : a ≤ l) (hb : r ≤ b)
    (e : Bin X l r) (hc : binCount X l r ≤ K)
    (strict : ∀ i j, i < j → X j ≤ b → X i < X j)
    (small : heightBound n K J (r-l) ≤ 1/2) :
    |binGap X l r-linearGap X l r| ≤
      8*(error K J+1)*(r-l)^2 + (|discrepancy X l r| *(2*relativeHeight X l r^2) +
        2*(discrepancy X l r^2 + binCount X l r)/n) := by
  have distinct : Set.InjOn X {i | X i ∈ Ioc l r} := by
    intro i hi j hj h
    change X i ∈ Ioc l r at hi
    change X j ∈ Ioc l r at hj
    rcases lt_trichotomy i j with ht|ht|ht
    · exact ((strict i j ht (hj.2.trans hb)).ne h).elim
    · exact ht
    exact ((strict j i ht (hi.2.trans hb)).ne h.symm).elim
  apply linear_gap_error e (w.left.trans ha) (hb.trans w.right) distinct
    (fun _ ht => w.prefix_error ha hb distinct hc ht)
  have hh := (abs_le.mp ((w.relative_height ha hb e hc).trans small)).1
  unfold relativeHeight at hh
  linarith
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
