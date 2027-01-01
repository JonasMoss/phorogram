import RmgGap.Cell
import HistogramAIC.LikelihoodRetained
import Mathlib

/-! # The parts of the gain and the gap of one bin

The gain of a bin over the truth is its deviance minus its bias plus a centred sum, called the
wobble. The gap of a bin is the symmetric deviance plus the same wobble. -/

open MeasureTheory Set Real
noncomputable section
namespace OracleCount.RmgGap
open HistogramAIC.LikelihoodPilot HistogramAIC.LikelihoodPilot.Search
  HistogramAIC.LikelihoodPilot.Search.Mean HistogramAIC.LikelihoodPilot.Search.Mean.Grid
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation

variable {n : ℕ} {X : Sample n} {l r : ℝ}

/-- The centred sum of log(mean height / density) over a bin. -/
def wobble (X : Sample n) (l r : ℝ) :=
  (∑ i, if X i ∈ Ioc l r then log (avg l r) - log (density (X i)) else 0) + n*cell l r

theorem avg_eq (l r : ℝ) : density ((l+r)/2) = avg l r := by unfold density avg; ring

theorem mass_eq (n : ℕ) (l r : ℝ) : mass n l r = n*(r-l)*avg l r := by
  unfold mass cdf avg; ring

theorem gain_eq (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1) :
    Segment.gain X l r = excess X l r + wobble X l r - n*cell l r := by
  have := residual_eq e hl hr
  rw [avg_eq] at this
  unfold wobble; linarith

/-- The mean of log(mean height / density) over a bin is minus the bias. -/
theorem cell_integral (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) :
    ∫ x in Ioc l r, log (avg l r / density x) ∂linearLaw = -cell l r := by
  have hg := pos hl h
  let f := fun x => log (avg l r / density x)
  have eq : (fun x => density x * (Ioc l r).indicator f x) =
      (Ioc l r).indicator (fun x => -(density x*(log (density x)-log (avg l r)))) := by
    ext x
    by_cases hx : x ∈ Ioc l r
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      simp only [f]
      rw [log_div hg.ne' (by unfold density; linarith [hx.1])]
      ring
    simp [indicator_of_notMem hx]
  rw [← integral_indicator measurableSet_Ioc, integrate_linear, eq,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hl hr), integral_neg]
  congr 1
  have h1 := integral_diff hl h hr (avg l r)
  have h2 : (∫ x in Ioc l r, density x - avg l r) = 0 := by
    have := integral_trial h (exp 1)
    have hc : Continuous density := by unfold density; fun_prop
    rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _) (by simp)]
    unfold density avg
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  have hd : IntegrableOn (fun x => density x - avg l r) (Ioc l r) volume :=
    (Continuous.integrableOn_Icc (by unfold density; fun_prop)).mono_set Ioc_subset_Icc_self
  have hi : IntegrableOn (fun x => entropy x - (density x * log (avg l r) - avg l r)) (Ioc l r) :=
    (entropy_int.mono_set (Ioc_subset_Ioc hl hr)).sub
      ((Continuous.integrableOn_Icc (by unfold density; fun_prop)).mono_set Ioc_subset_Icc_self)
  have h3 := integral_add hi hd
  rw [h1, h2, add_zero] at h3
  unfold cell Grid.best
  rw [← h3]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  simp only [entropy]
  ring

theorem linear_mass (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) :
    (n:ℝ)*linearLaw.real (Ioc l r) = mass n l r := by
  rw [affine_mass hl h hr]; unfold mass cdf density; ring

/-- The gap of a bin. -/
theorem gap_eq (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1) :
    binGap X l r = ((binCount X l r:ℝ) - mass n l r)*log (binCount X l r/mass n l r) +
      wobble X l r := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i, _⟩ := e.occ; exact_mod_cast i.pos
  have hk : 0 < (binCount X l r:ℝ) := by exact_mod_cast (show 0 < binCount X l r from e.count)
  have hw := sub_pos.mpr e.lt
  have hg := pos hl e.lt.le
  have hh : 0 < Trade.ht X l r := by unfold Trade.ht; positivity
  have h1 := population_prefix hl e.lt.le hr hh
  have h2 := population_prefix hl e.lt.le hr hg
  rw [cell_integral hl e.lt.le hr] at h2
  have hf : 0 < density r := by unfold density; linarith
  have e1 : log (binCount X l r/mass n l r) = log (Trade.ht X l r) - log (avg l r) := by
    rw [← log_div hh.ne' hg.ne', mass_eq]
    unfold Trade.ht
    congr 1
    field_simp
  have e2 : (∑ i, if X i ∈ Ioc l r then log (Trade.ht X l r/density (X i)) else 0) =
      (binCount X l r:ℝ)*(log (Trade.ht X l r) - log (avg l r)) +
        ∑ i, if X i ∈ Ioc l r then log (avg l r) - log (density (X i)) else 0 := by
    unfold binCount
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rename_i hi
      rw [log_div hh.ne' (by unfold density; linarith [hi.1])]; ring
    · simp
  rw [log_div hh.ne' hf.ne'] at h1
  rw [log_div hg.ne' hf.ne'] at h2
  have e3 : mass n l r = n*trend l r := rfl
  unfold binGap wobble
  dsimp only
  rw [e2, h1, e1, e3]
  linear_combination (n:ℝ)*h2

/-- The wobble in terms of the counts to the left of each point. -/
theorem wobble_prefix (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1) :
    wobble X l r = ((binCount X l r:ℝ) - mass n l r)*(log (avg l r) - log (density r)) +
      ∫ t in Ioc l r, (opened X l t - n*trend l t)*invD t := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i, _⟩ := e.occ; exact_mod_cast i.pos
  have hk : 0 < (binCount X l r:ℝ) := by exact_mod_cast (show 0 < binCount X l r from e.count)
  have hw := sub_pos.mpr e.lt
  have hg := pos hl e.lt.le
  have hh : 0 < Trade.ht X l r := by unfold Trade.ht; positivity
  have hf : 0 < density r := by unfold density; linarith
  have h1 := gap_eq e hl hr
  rw [gap_prefix e hl hr] at h1
  have e1 : log (binCount X l r/mass n l r) = log (Trade.ht X l r) - log (avg l r) := by
    rw [← log_div hh.ne' hg.ne', mass_eq]
    unfold Trade.ht
    congr 1
    field_simp
  rw [e1, log_div hh.ne' hf.ne'] at h1
  linarith

theorem log_diff {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) : |log a - log b| ≤ 2*|a-b| := by
  have key : ∀ a b : ℝ, 1/2 ≤ a → 1/2 ≤ b → log a - log b ≤ 2*|a-b| := fun a b ha hb => by
    have h := log_le_sub_one_of_pos (div_pos (show 0 < a by linarith) (show 0 < b by linarith))
    rw [log_div (by linarith) (by linarith)] at h
    refine h.trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith [le_abs_self (a-b), abs_nonneg (a-b)]
  rw [abs_le]
  have h1 := key a b ha hb
  have h2 := key b a hb ha
  rw [abs_sub_comm] at h2
  constructor <;> linarith

theorem exp_quad {x : ℝ} (h : |x| ≤ 1) : exp x ≤ 1 + x + x^2 := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2
  linarith

/-- The wobble has a Gaussian upper tail. -/
theorem wobble_tail (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (hw : t*(r-l) ≤ 1) (s : ℝ) :
    (iid n).real {X | s ≤ wobble X l r} ≤ exp (2*t^2*(n*(r-l)^3) - t*s) := by
  have hg := pos hl h
  have hg2 : 1/2 ≤ avg l r := by unfold avg; linarith
  have hw0 := sub_nonneg.mpr h
  let u := (Ioc l r).indicator fun x => log (avg l r/density x)
  have hu : ∀ x, |u x| ≤ r-l := fun x => by
    by_cases hx : x ∈ Ioc l r
    · have hd : 1/2 ≤ density x := by unfold density; linarith [hx.1]
      simp only [u]
      rw [indicator_of_mem hx, log_div hg.ne' (by linarith)]
      refine (log_diff hg2 hd).trans ?_
      have : |avg l r - density x| ≤ (r-l)/2 := by
        rw [abs_le]; unfold avg density; constructor <;> linarith [hx.1, hx.2]
      linarith
    · simp only [u]; rw [indicator_of_notMem hx, abs_zero]; exact hw0
  have um : Measurable u := by
    refine Measurable.indicator ?_ measurableSet_Ioc
    unfold density; fun_prop
  have iu : Integrable u linearLaw := (integrable_const (r-l)).mono' um.aestronglyMeasurable
    (ae_of_all _ hu)
  have iu2 : Integrable (fun x => u x^2) linearLaw :=
    (integrable_const ((r-l)^2)).mono' (um.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu x) 2)
  have m1 : ∫ x, u x ∂linearLaw = -cell l r := by
    simp only [u]; rw [integral_indicator measurableSet_Ioc, cell_integral hl h hr]
  have m2 : ∫ x, u x^2 ∂linearLaw ≤ 2*(r-l)^3 := by
    have : ∫ x, u x^2 ∂linearLaw ≤ ∫ x, (Ioc l r).indicator (fun _ => (r-l)^2) x ∂linearLaw := by
      refine integral_mono iu2 ((integrable_const _).indicator measurableSet_Ioc) fun x => ?_
      by_cases hx : x ∈ Ioc l r
      · dsimp only
        rw [indicator_of_mem hx, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu x) 2
      · simp [u, hx]
    refine this.trans ?_
    rw [integral_indicator_const _ measurableSet_Ioc, affine_mass hl h hr, smul_eq_mul]
    have : (density l + (r-l)/2)*(r-l) ≤ 2*(r-l) :=
      mul_le_mul_of_nonneg_right (by unfold density; linarith) hw0
    calc _ ≤ 2*(r-l)*(r-l)^2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          unfold density; nlinarith
      _ = _ := by ring
  let F := fun x => exp (t*u x)
  have hF : ∀ x, F x ≤ 1 + t*u x + t^2*u x^2 := fun x => by
    have : |t*u x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht]; exact (mul_le_mul_of_nonneg_left (hu x) ht).trans hw
    calc _ ≤ 1 + t*u x + (t*u x)^2 := exp_quad this
      _ = _ := by ring
  have i3 : Integrable (fun x => 1 + t*u x + t^2*u x^2) linearLaw :=
    ((integrable_const _).add (iu.const_mul t)).add (iu2.const_mul _)
  have iF : Integrable F linearLaw := i3.mono' (um.const_mul t).exp.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hF x)
  have mF : ∫ x, F x ∂linearLaw ≤ exp (2*t^2*(r-l)^3 - t*cell l r) := by
    refine (integral_mono iF i3 hF).trans ?_
    have i4 : Integrable (fun x => 1 + t*u x) linearLaw :=
      (integrable_const _).add (iu.const_mul t)
    rw [integral_add i4 (iu2.const_mul _), integral_add (integrable_const _) (iu.const_mul t), integral_const_mul, integral_const_mul, m1]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    have := mul_le_mul_of_nonneg_left m2 (sq_nonneg t)
    linarith [add_one_le_exp (2*t^2*(r-l)^3 - t*cell l r)]
  let Y := fun X : Sample n => ∏ i, F (X i)
  have iY : Integrable Y (iid n) :=
    Integrable.fintype_prod (f := fun _ : Fin n => F) fun _ => iF
  have eY : ∀ X : Sample n, Y X = exp (t*(wobble X l r - n*cell l r)) := fun X => by
    simp only [Y, F]
    rw [← exp_sum, ← Finset.mul_sum]
    congr 2
    unfold wobble
    rw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : X i ∈ Ioc l r
    · simp only [u]
      rw [indicator_of_mem hx, ite_eq_left hx, log_div hg.ne' (by unfold density; linarith [hx.1])]
    · simp [u, hx]
  have mY : ∫ X, Y X ∂iid n ≤ exp (n*(2*t^2*(r-l)^3 - t*cell l r)) := by
    unfold Y iid
    rw [integral_fintype_prod_eq_prod (fun _ : Fin n => F)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, exp_natCast_mul]
    exact pow_le_pow_left₀ (integral_nonneg fun x => (exp_pos _).le) mF _
  have sub : {X : Sample n | s ≤ wobble X l r} ⊆ {X | exp (t*(s - n*cell l r)) ≤ Y X} := by
    intro X hX
    rw [mem_ofPred_eq, eY, exp_le_exp]
    have : s ≤ wobble X l r := hX
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  refine (measureReal_mono sub).trans ?_
  refine le_of_mul_le_mul_left ?_ (exp_pos (t*(s - n*cell l r)))
  refine ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => by
    change 0 ≤ Y X; rw [eY]; positivity) iY _).trans mY).trans (le_of_eq ?_)
  rw [← exp_add]; congr 1; ring

variable {x y : ℝ}

theorem prefix_int (X : Sample n) (hl : 0 ≤ l) :
    IntegrableOn (fun t => (opened X l t - n*trend l t)*invD t) (Ioc l r) volume := by
  have ht : IntegrableOn (fun t => trend l t * invD t) (Ioc l r) volume :=
    ((show Continuous (trend l) by unfold trend; fun_prop).continuousOn.mul
      (inv_cont hl)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ((observed_prefix X hl).1.sub (ht.const_mul (n:ℝ))).congr_fun (fun t _ => ?_)
    measurableSet_Ioc
  simp only [Pi.sub_apply]; ring

theorem opened_split (X : Sample n) (h : l ≤ x) {t : ℝ} (ht : x < t) :
    opened X l t = binCount X l x + opened X x t := by
  unfold opened binCount
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mem_Ioo, mem_Ioc]
  split_ifs <;> first | (norm_num; done) | grind

/-- Moving both ends of a bin inwards by at most d changes the wobble little. -/
theorem wobble_round (e : Bin X l r) (e' : Bin X x y) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hx : l ≤ x) (hy : y ≤ r) {d σ S : ℝ} (hx' : x ≤ l+d) (hy' : r ≤ y+d) (hS : 0 ≤ S)
    (h1 : |(binCount X l x:ℝ) - mass n l x| ≤ σ) (h2 : |(binCount X y r:ℝ) - mass n y r| ≤ σ)
    (h3 : |(binCount X x y:ℝ) - mass n x y| ≤ S)
    (h4 : ∀ t ∈ Ioc l r, |opened X l t - n*trend l t| ≤ S) :
    wobble X l r ≤ wobble X x y + 4*(r-l)*σ + 8*d*S := by
  have hxy := e'.lt
  have hd : 0 ≤ d := by linarith
  have hσ : 0 ≤ σ := (abs_nonneg _).trans h1
  have inv : ∀ t, l < t → 0 ≤ invD t ∧ invD t ≤ 2 := fun t ht => by
    have : 1/2 ≤ density t := by unfold density; linarith
    unfold invD
    exact ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; linarith⟩
  have ip := prefix_int (r := r) X hl
  have piece : ∀ a b, l ≤ a → a ≤ b → b ≤ r → b - a ≤ d →
      ∫ t in Ioc a b, (opened X l t - n*trend l t)*invD t ≤ 2*d*S := fun a b ha hab hb hba => by
    have := setIntegral_mono_on (ip.mono_set (Ioc_subset_Ioc ha hb))
      (integrableOn_const (C := S*2) (s := Ioc a b)) measurableSet_Ioc fun t ht => by
        have hi := inv t (ha.trans_lt ht.1)
        have hh := (abs_le.mp (h4 t ⟨ha.trans_lt ht.1, ht.2.trans hb⟩)).2
        calc _ ≤ S*invD t := mul_le_mul_of_nonneg_right hh hi.1
          _ ≤ S*2 := mul_le_mul_of_nonneg_left hi.2 hS
    refine this.trans ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
    nlinarith
  have s1 : ∫ t in Ioc l r, (opened X l t - n*trend l t)*invD t =
      (∫ t in Ioc l x, (opened X l t - n*trend l t)*invD t) +
      ((∫ t in Ioc x y, (opened X l t - n*trend l t)*invD t) +
        ∫ t in Ioc y r, (opened X l t - n*trend l t)*invD t) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (ip.mono_set (Ioc_subset_Ioc hx hy)) (ip.mono_set (Ioc_subset_Ioc (hx.trans hxy.le) le_rfl)),
      Ioc_union_Ioc_eq_Ioc hxy.le hy,
      ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (ip.mono_set (Ioc_subset_Ioc le_rfl (hxy.le.trans hy)))
        (ip.mono_set (Ioc_subset_Ioc hx le_rfl)),
      Ioc_union_Ioc_eq_Ioc hx (hxy.le.trans hy)]
  have iI : IntegrableOn invD (Ioc x y) volume :=
    (inv_cont (hl.trans hx)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have s2 : ∫ t in Ioc x y, (opened X l t - n*trend l t)*invD t ≤ 2*(r-l)*σ +
      ∫ t in Ioc x y, (opened X x t - n*trend x t)*invD t := by
    have e1 : ∫ t in Ioc x y, (opened X l t - n*trend l t)*invD t =
        ∫ t in Ioc x y, (((binCount X l x:ℝ) - mass n l x)*invD t +
          (opened X x t - n*trend x t)*invD t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [opened_split X hx ht.1]
      unfold mass trend; ring
    rw [e1, integral_add (iI.const_mul _) (prefix_int X (hl.trans hx)), integral_const_mul]
    have b1 : 0 ≤ ∫ t in Ioc x y, invD t :=
      setIntegral_nonneg measurableSet_Ioc fun t ht => (inv t (hx.trans_lt ht.1)).1
    have b2 : ∫ t in Ioc x y, invD t ≤ 2*(r-l) := by
      refine (setIntegral_mono_on iI (integrableOn_const (C := (2:ℝ))) measurableSet_Ioc
        fun t ht => (inv t (hx.trans_lt ht.1)).2).trans ?_
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hxy.le, smul_eq_mul]; linarith
    have b3 := mul_le_mul (abs_le.mp h1).2 b2 b1 hσ
    linarith
  have c1 := count_add X hx (hxy.le.trans hy)
  have c2 := count_add X hxy.le hy
  have cc : (binCount X l r:ℝ) - mass n l r = ((binCount X l x:ℝ) - mass n l x) +
      ((binCount X x y:ℝ) - mass n x y) + ((binCount X y r:ℝ) - mass n y r) := by
    rw [c1, c2]; push_cast; unfold mass; ring
  have gl : 1/2 ≤ avg l r := by unfold avg; linarith
  have gl' : 1/2 ≤ avg x y := by unfold avg; linarith
  have fr : 1/2 ≤ density r := by unfold density; linarith
  have fy : 1/2 ≤ density y := by unfold density; linarith
  have q1 : |log (avg l r) - log (density r)| ≤ r-l := by
    refine (log_diff gl fr).trans ?_
    rw [abs_sub_comm, abs_of_nonneg (by unfold density avg; linarith)]
    unfold density avg; linarith
  have q2 : |(log (avg l r) - log (density r)) - (log (avg x y) - log (density y))| ≤ 4*d := by
    have p1 := log_diff gl gl'
    have p2 := log_diff fr fy
    have p3 : |avg l r - avg x y| ≤ d/2 := by
      rw [abs_le]; unfold avg; constructor <;> linarith
    have p4 : |density r - density y| ≤ d := by
      rw [abs_le]; unfold density; constructor <;> linarith
    calc _ = |(log (avg l r) - log (avg x y)) - (log (density r) - log (density y))| := by
          congr 1; ring
      _ ≤ |log (avg l r) - log (avg x y)| + |log (density r) - log (density y)| := abs_sub _ _
      _ ≤ _ := by linarith
  rw [wobble_prefix e hl hr, wobble_prefix e' (hl.trans hx) (hy.trans hr), cc, s1]
  set A := (binCount X l x:ℝ) - mass n l x
  set B := (binCount X x y:ℝ) - mass n x y
  set D := (binCount X y r:ℝ) - mass n y r
  set P := log (avg l r) - log (density r)
  set Q := log (avg x y) - log (density y)
  have w0 : 0 ≤ r-l := by linarith
  have t1 : A*P ≤ σ*(r-l) := (le_abs_self _).trans
    ((abs_mul A P).trans_le (mul_le_mul h1 q1 (abs_nonneg _) hσ))
  have t2 : D*P ≤ σ*(r-l) := (le_abs_self _).trans
    ((abs_mul D P).trans_le (mul_le_mul h2 q1 (abs_nonneg _) hσ))
  have t3 : B*(P-Q) ≤ S*(4*d) := (le_abs_self _).trans
    ((abs_mul B (P-Q)).trans_le (mul_le_mul h3 q2 (abs_nonneg _) hS))
  have p1 := piece l x le_rfl hx (hxy.le.trans hy) (by linarith)
  have p2 := piece y r (hx.trans hxy.le) hy le_rfl (by linarith)
  have : (A+B+D)*P = A*P + D*P + B*(P-Q) + B*Q := by ring
  rw [this]
  linarith

end OracleCount.RmgGap
