import BrownianRange.Normal
import HaarRisk.CartBridge
import HaarRisk.CartCap

/-! # The bridge in the middle half

Put T(p) = 2 (W(p) - p W(1)) for a Brownian path W. On [1/4,3/4] the process T is a line with two random
ends plus a Brownian motion on another clock, and the three parts are independent. So T crosses the
level x in the middle half with probability at least exp(-x²/2)/√2 (`bridge_cross`). -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace MiddleCut
open OracleCount.Penalised.Local (Path wiener wiener_brownian)
open OracleCount.Cart OracleCount.BrownianRange

/-- Three values of the path with weights. -/
def three (a x : Fin 3 → ℝ) (W : Path) : ℝ := ∑ i, a i * W (x i)

theorem three_L2 {a x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) : MemLp (three a x) 2 wiener := by
  unfold three
  exact memLp_finsetSum _ fun i _ => (eval_L2 (hx i)).const_mul _

theorem three_mul {a x b y : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ∫ W, three a x W * three b y W ∂wiener = ∑ i, ∑ j, a i * b j * min (x i) (y j) := by
  have hi (i j : Fin 3) : Integrable (fun W : Path => a i * W (x i) * (b j * W (y j))) wiener := by
    refine (((eval_L2 (hx i)).integrable_mul (eval_L2 (hy j))).const_mul (a i * b j)).congr
      (ae_of_all _ fun W => ?_)
    simp only [Pi.mul_apply]; ring
  simp only [three, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← eval_cov (hx i) (hy j), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun W => by ring)

theorem three_mean {a x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) : ∫ W, three a x W ∂wiener = 0 := by
  unfold three
  rw [integral_finsetSum _ fun i _ => ((eval_L2 (hx i)).integrable one_le_two).const_mul _]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, eval_mean (hx i), mul_zero]

theorem three_cov {a x b y : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    cov[three a x, three b y; wiener] = ∑ i, ∑ j, a i * b j * min (x i) (y j) := by
  rw [covariance_eq_sub (three_L2 hx) (three_L2 hy), three_mean hx, zero_mul, sub_zero]
  exact three_mul hx hy

theorem three_meas (a x : Fin 3 → ℝ) : Measurable (three a x) :=
  Finset.measurable_sum _ fun _ _ => (ContinuousMap.measurable_eval _).const_mul _

/-- Any family of such sums is jointly Gaussian. -/
theorem three_gauss {ι : Type*} {a x : ι → Fin 3 → ℝ} (hx : ∀ k i, 0 ≤ x k i) :
    IsGaussianProcess (fun k => three (a k) (x k)) wiener := by
  classical
  refine wiener_brownian.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess fun k => ?_
  let S : Finset ℝ≥0 := Finset.univ.image fun i => (⟨x k i, hx k i⟩ : ℝ≥0)
  exact ⟨S, ∑ i, a k i • ContinuousLinearMap.proj ⟨⟨x k i, hx k i⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
    fun W => by simp [three, S]; rfl⟩

/-- Twice the bridge of W. -/
def twice (p : ℝ) (W : Path) : ℝ := 2*(W p - p*W 1)

/-- The mean of the two end values. -/
def centre (W : Path) : ℝ := three ![1,1,-1] ![1/4,3/4,1] W
/-- Half their difference. -/
def half (W : Path) : ℝ := three ![1,-1,1/2] ![1/4,3/4,1] W
/-- The Brownian motion inside. -/
def inner (t : ℝ≥0) (W : Path) : ℝ := three ![2+t,-2,-t] ![frac t,1/4,3/4] W

theorem frac_clock (t : ℝ≥0) : (2+(t:ℝ))*frac t = 1/2+3*t/4 := by
  unfold frac; have : (2:ℝ)+t ≠ 0 := by positivity
  field_simp; ring

theorem frac_mono : Monotone frac := fun s t h => by
  have hs : (0:ℝ) ≤ s := s.2
  have ht : (s:ℝ) ≤ t := h
  unfold frac
  have : (s:ℝ)/(2*(2+s)) ≤ t/(2*(2+t)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

/-- The line through the ends plus the inner motion is the bridge. -/
theorem segment (t : ℝ≥0) (W : Path) : bridge inner (centre W) (half W) t W = twice (frac t) W := by
  have h := frac_clock t
  have h0 : 1+(t:ℝ)/2 ≠ 0 := by positivity
  rw [bridge, div_eq_iff h0]
  simp only [centre, half, inner, three, Fin.sum_univ_three, twice, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (W 1) * h

theorem ends_pos (i : Fin 3) : 0 ≤ (![1/4,3/4,1] : Fin 3 → ℝ) i := by fin_cases i <;> norm_num
theorem inner_pos (t : ℝ≥0) (i : Fin 3) : 0 ≤ (![frac t,1/4,3/4] : Fin 3 → ℝ) i := by
  have := (frac_bounds t).1
  fin_cases i <;> simp <;> linarith

theorem inner_brownian : IsPreBrownianReal inner wiener := by
  refine IsGaussianProcess.isPreBrownianReal_of_covariance (three_gauss inner_pos)
    (fun t => three_mean (inner_pos t)) fun s t h => ?_
  refine (three_cov (inner_pos s) (inner_pos t)).trans ?_
  have hs := frac_clock s
  have ht := frac_clock t
  obtain ⟨s1, s2⟩ := frac_bounds s
  obtain ⟨t1, t2⟩ := frac_bounds t
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [min_eq_left (frac_mono h), min_eq_right s1, min_eq_left s2, min_eq_left t1, min_self,
    min_eq_left (show (1/4:ℝ) ≤ 3/4 by norm_num), min_eq_right t2,
    min_eq_right (show (1/4:ℝ) ≤ 3/4 by norm_num), min_self]
  linear_combination 2*hs - (s:ℝ)*ht

theorem centre_law : HasLaw centre centerLaw wiener := by
  have hg : HasGaussianLaw centre wiener :=
    (three_gauss (ι := Unit) (a := fun _ => ![1,1,-1]) (x := fun _ => ![1/4,3/4,1]) fun _ => ends_pos).hasGaussianLaw_eval ()
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, centerLaw, show ∫ W, centre W ∂wiener = 0 from three_mean ends_pos]
  congr 1
  rw [← covariance_self hg.aemeasurable]
  have := three_cov (a := ![1,1,-1]) (b := ![1,1,-1]) ends_pos ends_pos
  change cov[centre, centre; wiener] = _ at this
  rw [this]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  apply NNReal.eq
  rw [Real.coe_toNNReal]
  · norm_num
  · norm_num

theorem parts_indep : IndepFun (fun W (i : Bool) => if i then centre W else half W) (fun W t => inner t W) wiener := by
  let X (i : Bool) (W : Path) : ℝ := if i then centre W else half W
  have e (i : Bool) : X i = three (if i then ![1,1,-1] else ![1,-1,1/2]) ![1/4,3/4,1] := by
    cases i <;> rfl
  have hj : IsGaussianProcess (Sum.elim X inner) wiener := by
    have := three_gauss (ι := Bool ⊕ ℝ≥0)
      (a := Sum.elim (fun i => if i then ![1,1,-1] else ![1,-1,1/2]) fun t => ![2+(t:ℝ),-2,-t])
      (x := Sum.elim (fun _ => ![1/4,3/4,1]) fun t => ![frac t,1/4,3/4])
      (fun k => by cases k; exacts [ends_pos, inner_pos _])
    convert this using 1
    ext k W
    rcases k with i | t
    · exact congrFun (e i) W
    · rfl
  refine hj.indepFun_of_covariance_eq_zero (fun i => ?_) (fun t => (three_meas _ _).aemeasurable) fun i t => ?_
  · rw [e]; exact (three_meas _ _).aemeasurable
  rw [e]
  refine (three_cov ends_pos (inner_pos t)).trans ?_
  have ht := frac_clock t
  obtain ⟨t1, t2⟩ := frac_bounds t
  cases i <;>
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true,
      Bool.false_eq_true, ite_false]
    rw [min_eq_left t1, min_eq_right t2, min_eq_right (show frac t ≤ 1 by linarith), min_self, min_self,
      min_eq_left (show (1/4:ℝ) ≤ 3/4 by norm_num), min_eq_right (show (1/4:ℝ) ≤ 3/4 by norm_num),
      min_eq_right (show (1/4:ℝ) ≤ 1 by norm_num), min_eq_right (show (3/4:ℝ) ≤ 1 by norm_num)]
    linarith

theorem inner_zero (W : Path) : inner 0 W = 0 := by
  simp [inner, three, Fin.sum_univ_three, frac]

theorem frac_cont : Continuous frac := by
  unfold frac
  have h1 : Continuous fun t : ℝ≥0 => (t:ℝ) := NNReal.continuous_coe
  have h2 : Continuous fun t : ℝ≥0 => 2*(2+(t:ℝ)) := by fun_prop
  have h3 (t : ℝ≥0) : 2*(2+(t:ℝ)) ≠ 0 := by have : (0:ℝ) ≤ t := t.2; positivity
  exact continuous_const.add (h1.div h2 h3)

theorem inner_cont (W : Path) : Continuous (inner · W) := by
  have := frac_cont
  have h : (inner · W) = fun t : ℝ≥0 => (2+(t:ℝ))*W (frac t) + -2*W (1/4) + -(t:ℝ)*W (3/4) := by
    ext t; simp [inner, three, Fin.sum_univ_three]
  rw [h]; fun_prop

/-- A dense sequence of places in the middle half. -/
def clock (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

/-- The bridge passes the level x at one of these places. -/
theorem bridge_cross (x : ℝ) :
    Real.exp (-x^2/2)/√2 ≤ wiener.real {W | ∃ n, x < twice (frac (clock n)) W} := by
  let S : Set ((Bool → ℝ) × (ℝ≥0 → ℝ)) :=
    {z | ∃ n, x < (z.1 true + z.1 false + (z.1 true - z.1 false)*(clock n:ℝ)/2 + z.2 (clock n))/(1+(clock n:ℝ)/2)}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_exists]
    exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (by fun_prop)
  let X (W : Path) (i : Bool) : ℝ := if i then centre W else half W
  have mX : Measurable X := measurable_pi_iff.mpr fun i => by
    cases i
    · exact three_meas _ _
    · exact three_meas _ _
  have mI : Measurable fun (W : Path) (t : ℝ≥0) => inner t W := measurable_pi_iff.mpr fun t => three_meas _ _
  have hpre : {W | ∃ n, x < twice (frac (clock n)) W} = (fun W => (X W, fun t => inner t W)) ⁻¹' S := by
    ext W
    refine exists_congr fun q => ?_
    rw [← segment]; simp [bridge, X]
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mI.aemeasurable).mp parts_indep
  have p1 : IsProbabilityMeasure (wiener.map X) := (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (wiener.map fun (W : Path) (t : ℝ≥0) => inner t W) :=
    (Measure.isProbabilityMeasure_map_iff mI.aemeasurable).2 inferInstance
  -- for fixed ends
  have fixed (a d : ℝ) : Real.exp (-(x-a)^2) ≤ wiener.real {W | ∃ n, x < bridge inner a d (clock n) W} := by
    have cl (y : ℝ) (hy : x < y) : Real.exp (-(y-a)^2) ≤ wiener.real {W | ∃ n, x < bridge inner a d (clock n) W} := by
      refine crossing (inner_brownian.isFilteredPreBrownianReal_natural fun t => (three_meas _ _).stronglyMeasurable)
        inner_cont inner_zero y a d (ae_of_all _ fun W t ht => ?_)
      have hc : Continuous fun t : ℝ≥0 => bridge inner a d t W := by
        unfold bridge
        have := inner_cont W
        have h1 : Continuous fun t : ℝ≥0 => a+d+(a-d)*(t:ℝ)/2+inner t W := by fun_prop
        have h2 : Continuous fun t : ℝ≥0 => 1+(t:ℝ)/2 := by fun_prop
        have h3 (t : ℝ≥0) : 1+(t:ℝ)/2 ≠ 0 := by have : (0:ℝ) ≤ t := t.2; positivity
        exact h1.div h2 h3
      have ho : IsOpen {t : ℝ≥0 | x < bridge inner a d t W} := isOpen_lt continuous_const hc
      obtain ⟨q, h1⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open ho ⟨t, hy.trans_le ht⟩
      exact ⟨q, h1⟩
    have ht : Filter.Tendsto (fun y => Real.exp (-(y-a)^2)) (nhdsWithin x (Ioi x)) (nhds (Real.exp (-(x-a)^2))) :=
      (Continuous.tendsto (by fun_prop) x).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin cl)
  have i1 : Integrable (fun a => Real.exp (-(x-a)^2)) centerLaw := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have i2 : Integrable (fun W => Real.exp (-(x-centre W)^2)) wiener :=
    by
    rw [← centre_law.map_eq] at i1
    exact i1.comp_aemeasurable centre_law.aemeasurable
  have slice (z : Bool → ℝ) : (wiener.map fun (W : Path) (t : ℝ≥0) => inner t W).real (Prod.mk z ⁻¹' S) =
      wiener.real {W | ∃ n, x < bridge inner (z true) (z false) (clock n) W} := by
    rw [measureReal_def, Measure.map_apply mI (measurable_prodMk_left hS)]; rfl
  rw [← OracleCount.Cart.average, hpre, measureReal_def, ← Measure.map_apply (mX.prodMk mI) hS, hprod, ← measureReal_def,
    ← centre_law.integral_comp i1.aestronglyMeasurable]
  have h1 : ((wiener.map X).prod (wiener.map fun (W : Path) (t : ℝ≥0) => inner t W)).real S =
      ∫ z, (wiener.map fun (W : Path) (t : ℝ≥0) => inner t W).real (Prod.mk z ⁻¹' S) ∂wiener.map X := by
    rw [measureReal_def, Measure.prod_apply hS]
    exact (integral_toReal (measurable_measure_prodMk_left hS).aemeasurable (ae_of_all _ fun z => measure_lt_top _ _)).symm
  have i3 := Measure.integrable_measure_prodMk_left (μ := wiener.map X)
    (ν := wiener.map fun (W : Path) (t : ℝ≥0) => inner t W) hS (measure_ne_top _ _)
  have i4 : Integrable (fun z => (wiener.map fun (W : Path) (t : ℝ≥0) => inner t W).real (Prod.mk z ⁻¹' S)) (wiener.map X) := i3
  rw [h1, integral_map mX.aemeasurable i4.aestronglyMeasurable]
  refine integral_mono i2 (i4.comp_measurable mX) fun W => ?_
  change _ ≤ (wiener.map fun (W : Path) (t : ℝ≥0) => inner t W).real (Prod.mk (X W) ⁻¹' S)
  rw [slice]
  exact fixed (centre W) (half W)

end MiddleCut
