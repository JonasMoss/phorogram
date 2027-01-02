module
public import Penalised.FastScanOutside
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Integration of a deterministic continuously differentiable weight
against a continuous path, and a local bound on the increment error. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanClock
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open ScanGaussian ScanUnique OracleCount.Penalised.Local
open scoped NNReal

structure Weight where
  g : ℝ → ℝ
  d : ℝ → ℝ
  deriv : ∀ t, HasDerivAt g (d t) t
  cont : Continuous d

variable (G : Weight) {s t : ℝ}

theorem Weight.cont_g (G : Weight) : Continuous G.g :=
  continuous_iff_continuousAt.mpr fun t => (G.deriv t).continuousAt

theorem primitive {f : ℝ → ℝ} (h : Continuous f) (t : ℝ) :
    HasDerivAt (fun t => ∫ x in (0:ℝ)..t, f x) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- Subtracting the initial product gives a path starting at zero
even for an input path that starts away from zero. -/
def Z (W : Path) : Path :=
  ⟨fun t => G.g t * W t - G.g 0 * W 0 - ∫ u in (0:ℝ)..t, G.d u * W u,
    ((G.cont_g.mul W.continuous).sub continuous_const).sub
      (continuous_iff_continuousAt.mpr fun t =>
        (primitive (G.cont.mul W.continuous) t).continuousAt)⟩

theorem Z_zero (W : Path) : Z G W 0 = 0 := by simp [Z]

theorem Z_meas : Measurable (Z G) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  have h : Continuous (fun p : Path × ℝ => G.d p.2 * p.1 p.2) :=
    (G.cont.comp continuous_snd).mul (by fun_prop)
  simp only [Z,ContinuousMap.coe_mk,intervalIntegral]
  refine Measurable.sub (by fun_prop) (Measurable.sub ?_ ?_)
  all_goals exact (h.stronglyMeasurable.integral_prod_right').measurable

theorem increment_eq (W : Path) (s t : ℝ) :
    Z G W t - Z G W s =
      G.g t * (W t - W s) - ∫ u in s..t, G.d u * (W u - W s) := by
  have hd : Continuous (fun x => G.d x * W x) := G.cont.mul W.continuous
  have he : Continuous (fun x => G.d x * W s) := G.cont.mul continuous_const
  simp only [Z,ContinuousMap.coe_mk]
  have h₁ : (∫ u in s..t, G.d u * (W u - W s)) =
      (∫ u in s..t, G.d u * W u) - (G.g t-G.g s)*W s := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _)
      (he.intervalIntegrable _ _),intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => G.deriv x)
        (G.cont.intervalIntegrable _ _)]
  rw [h₁,← intervalIntegral.integral_interval_sub_left (hd.intervalIntegrable 0 t)
    (hd.intervalIntegrable 0 s)]
  ring

theorem increment_bound (W : Path) (hst : s ≤ t) {K D R a : ℝ}
    (hg : |G.g t - a| ≤ K) (hd : ∀ u ∈ Icc s t, |G.d u| ≤ D)
    (hw : ∀ u ∈ Icc s t, |W u - W s| ≤ R) :
    |Z G W t - Z G W s - a * (W t - W s)| ≤
      K * |W t - W s| + D * (t-s) * R := by
  rw [increment_eq,sub_right_comm,← sub_mul]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (f := fun u => G.d u * (W u - W s)) (C := D*R) (by
      intro u hu
      rw [uIoc_of_le hst] at hu
      have hu' := Ioc_subset_Icc_self hu
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hd u hu') (hw u hu') (abs_nonneg _)
        ((abs_nonneg _).trans (hd u hu')))
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst),mul_right_comm D] at he

theorem increment_error (W : Path) (hst : s ≤ t) {K D R : ℝ}
    (hg : ∀ u ∈ Icc s t, |G.g u - 1| ≤ K) (hd : ∀ u ∈ Icc s t, |G.d u| ≤ D)
    (hw : ∀ u ∈ Icc s t, |W u - W s| ≤ R) :
    |(Z G W t - W t) - (Z G W s - W s)| ≤
      K * |W t - W s| + D * (t-s) * R := by
  rw [sub_sub_sub_comm]
  simpa only [one_mul] using increment_bound G W hst (hg t ⟨hst,le_rfl⟩) hd hw


/-- Variance clock. -/
def time (t : ℝ) := ∫ u in (0:ℝ)..t, (G.g u)^2

theorem time_zero : time G 0 = 0 := by simp [time]

theorem time_deriv (t : ℝ) : HasDerivAt (time G) (G.g t ^ 2) t :=
  primitive (G.cont_g.pow 2) t

theorem time_cont : Continuous (time G) :=
  continuous_iff_continuousAt.mpr fun t => (time_deriv G t).continuousAt

theorem time_mono : Monotone (time G) := by
  apply monotone_of_deriv_nonneg (fun _ => (time_deriv G _).differentiableAt)
  intro t
  rw [(time_deriv G t).deriv]
  exact sq_nonneg _

theorem time_nonneg (ht : 0 ≤ t) : 0 ≤ time G t :=
  (time_zero G).symm.le.trans (time_mono G ht)

private theorem point_exists (hst : s ≤ t) :
    ∃ q ∈ Icc s t, G.g q ^ 2 * (t-s) = time G t - time G s := by
  rcases hst.eq_or_lt with rfl|h
  · exact ⟨s,⟨le_rfl,le_rfl⟩,by simp⟩
  obtain ⟨q,hq,he⟩ := exists_hasDerivAt_eq_slope (time G) (fun q => (G.g q)^2) h
    (time_cont G).continuousOn (fun x _ => time_deriv G x)
  exact ⟨q,Ioo_subset_Icc_self hq,(eq_div_iff (sub_pos.mpr h).ne').mp he⟩

/-- Choosing a mean-value point on each mesh interval gives exact
Gaussian variances already at finite mesh. -/
private def point (s t : ℝ) :=
  if h : s ≤ t then (point_exists G h).choose else s

private theorem point_spec (hst : s ≤ t) :
    point G s t ∈ Icc s t ∧ G.g (point G s t)^2 * (t-s) = time G t - time G s := by
  rw [point,dite_eq_left hst]
  exact (point_exists G hst).choose_spec

private def piece (s t : ℝ) (W : Path) := G.g (point G s t) * (W t - W s)

private theorem piece_bound (W : Path) (hst : s ≤ t) {D R : ℝ}
    (hD : 0 ≤ D) (hd : ∀ u ∈ Icc s t, |G.d u| ≤ D)
    (hw : ∀ u ∈ Icc s t, |W u - W s| ≤ R) :
    |Z G W t - Z G W s - piece G s t W| ≤ 2*D*(t-s)*R := by
  have hq := (point_spec G hst).1
  have hg : |G.g t - G.g (point G s t)| ≤ D * (t-s) := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => G.deriv x)
      (G.cont.intervalIntegrable _ _),← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D) ?_).trans ?_
    · intro u hu
      rw [uIoc_of_le hq.2] at hu
      rw [Real.norm_eq_abs]
      exact hd u ⟨hq.1.trans hu.1.le,hu.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hq.2)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hq.1 _) hD
  refine (increment_bound G W hst hg hd hw).trans ?_
  have hp := sub_nonneg.mpr hst
  calc
    _ ≤ D*(t-s)*R+D*(t-s)*R :=
      add_le_add_left (mul_le_mul_of_nonneg_left (hw t ⟨hst,le_rfl⟩) (by positivity)) _
    _ = _ := by ring

private def mesh (s d : ℝ) (n : ℕ) := s+n*d

private theorem mesh_step (s d : ℝ) (n : ℕ) :
    mesh s d (n+1) = mesh s d n + d := by
  simp [mesh,add_mul,add_assoc]

private def approx (s d : ℝ) (W : Path) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, piece G (mesh s d i) (mesh s d (i+1)) W

private theorem approx_meas (s d : ℝ) (n : ℕ) :
    Measurable (fun W => approx G s d W n) := by
  unfold approx piece
  fun_prop

private theorem approx_past (hs : 0 ≤ s) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) (W : Path) :
    approx G s d (pastPath (mesh s d n) W) n = approx G s d W n := by
  have h (i : ℕ) (hi : i ≤ n) : mesh s d i ∈ Icc 0 (mesh s d n) := by
    unfold mesh
    exact ⟨by positivity,add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hi) hd) _⟩
  refine Finset.sum_congr rfl fun i hi => ?_
  have h' := Finset.mem_range.mp hi
  rw [piece,piece,pastPath_eq W (h i h'.le),pastPath_eq W (h (i+1) h')]

theorem independent (hs : 0 ≤ s) :
    IndepFun (pastPath s) (advance s) wiener := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (pastPath_meas _).aemeasurable
    (advance_meas _).aemeasurable,(pastPath_future hs).map_eq,advance_map hs]


theorem wiener_increment (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun W : Path => W t - W s) (gaussianReal 0 (t-s).toNNReal) wiener := by
  have h := wiener_brownian.toIsPreBrownianReal.hasLaw_sub (⟨t,hs.trans hst⟩ : ℝ≥0) ⟨s,hs⟩
  have he : nnDist t s = (t-s).toNNReal := by
    apply NNReal.eq
    simp only [coe_nnDist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),
      Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
  rw [← he]
  exact h

private theorem piece_law (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (piece G s t) (gaussianReal 0 (time G t - time G s).toNNReal) wiener := by
  have h := gaussianReal_const_mul (wiener_increment hs hst) (G.g (point G s t))
  rw [mul_zero] at h
  have he : NNReal.mk (G.g (point G s t)^2) (sq_nonneg _) * (t-s).toNNReal =
      (time G t - time G s).toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr hst),
      Real.coe_toNNReal _ (sub_nonneg.mpr (time_mono G hst))]
    exact (point_spec G hst).2
  rw [← he]
  exact h

private theorem approx_law (hs : 0 ≤ s) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    HasLaw (fun W => approx G s d W n)
      (gaussianReal 0 (time G (mesh s d n) - time G s).toNNReal) wiener := by
  induction n with
  | zero =>
    simp only [mesh,Nat.cast_zero,zero_mul,add_zero,sub_self,Real.toNNReal_zero,
      gaussianReal_zero_var,approx,Finset.range_zero,Finset.sum_empty]
    exact ⟨aemeasurable_const,by simp⟩
  | succ n ih =>
    let a := mesh s d n
    let b := mesh s d (n+1)
    have ha : s ≤ a := le_add_of_nonneg_right (by positivity)
    have hab : a ≤ b := by unfold a b; rw [mesh_step]; exact le_add_of_nonneg_right hd
    have ha' := hs.trans ha
    let J := fun W : Path => G.g (point G a b) * W (b-a)
    have he : J ∘ advance a = piece G a b := by
      funext W
      simp only [Function.comp_apply,J,advance,ContinuousMap.coe_mk,
        max_eq_left (sub_nonneg.mpr hab), add_sub_cancel,piece]
    have hi : IndepFun (fun W => approx G s d W n) (piece G a b) wiener := by
      have h := (independent ha').comp (approx_meas G s d n) (show Measurable J from
        measurable_const.mul (ContinuousMap.measurable_eval _))
      rw [he,show (fun W => approx G s d W n) ∘ pastPath a = (fun W => approx G s d W n)
        from funext (approx_past G hs hd n)] at h
      exact h
    have hl := gaussianReal_add_gaussianReal_of_indepFun hi ih (piece_law G ha' hab)
    have hv : (time G a - time G s).toNNReal + (time G b - time G a).toNNReal =
        (time G b - time G s).toNNReal := by
      rw [← Real.toNNReal_add (sub_nonneg.mpr (time_mono G ha))
        (sub_nonneg.mpr (time_mono G hab)),add_comm,sub_add_sub_cancel]
    rw [hv,add_zero] at hl
    refine ⟨(approx_meas ..).aemeasurable,?_⟩
    rw [show (fun W => approx G s d W (n+1)) = (fun W => approx G s d W n) + piece G a b by
      funext W
      exact Finset.sum_range_succ _ _]
    exact hl


private theorem mesh_bound (W : Path) {d D R : ℝ} {n : ℕ}
    (hd : 0 ≤ d) (hn : (n:ℝ)*d = t-s) (hD : 0 ≤ D)
    (hg : ∀ u ∈ Icc s t, |G.d u| ≤ D)
    (hw : ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, |x-y| ≤ d → |W x - W y| ≤ R) :
    |Z G W t - Z G W s - approx G s d W n| ≤ 2*D*(t-s)*R := by
  have hm (i : ℕ) (hi : i ≤ n) : mesh s d i ∈ Icc s t := by
    refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
    have he : (i:ℝ)*d ≤ (n:ℝ)*d := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd
    unfold mesh
    linarith
  let F := fun i => Z G W (mesh s d i)
  have he : Z G W t - Z G W s = ∑ i ∈ Finset.range n, (F (i+1)-F i) := by
    rw [Finset.sum_range_sub]
    simp [F,mesh,hn]
  rw [he,approx,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2*D*d*R) ?_).trans_eq ?_
  · intro i hi
    have hh := Finset.mem_range.mp hi
    have ha := hm i hh.le
    have hb := hm (i+1) hh
    have hab : mesh s d i ≤ mesh s d (i+1) := by rw [mesh_step];exact le_add_of_nonneg_right hd
    have hh' : mesh s d (i+1) - mesh s d i = d := by rw [mesh_step,add_sub_cancel_left]
    refine (piece_bound G W hab hD (fun u hu => hg u (Icc_subset_Icc ha.1 hb.2 hu))
      (fun u hu => hw u (Icc_subset_Icc ha.1 hb.2 hu) _ ha ?_)).trans_eq ?_
    · rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      exact (sub_le_sub_right hu.2 _).trans_eq hh'
    rw [hh']
  rw [Finset.card_range,nsmul_eq_mul,← hn]
  ring

private theorem approx_tendsto (hst : s ≤ t) (W : Path) :
    Tendsto (fun n : ℕ => approx G s ((t-s)/(n:ℝ)) W n)
      atTop (𝓝 (Z G W t - Z G W s)) := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s t) G.cont.continuousOn
  simp only [Real.norm_eq_abs] at hD
  have hd := (abs_nonneg _).trans (hD s ⟨le_rfl,hst⟩)
  have ht := sub_nonneg.mpr hst
  have h := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc s t) W.continuous.continuousOn)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let R := ε / (2*D*(t-s)+1)
  have hr : 0 < R := by unfold R;positivity
  obtain ⟨δ,hδ,hW⟩ := h R hr
  have hlim : Tendsto (fun n : ℕ => (t-s)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0] with n hn hn'
  have he : (n:ℝ)*((t-s)/(n:ℝ)) = t-s := mul_div_cancel₀ _ (by positivity)
  rw [Real.dist_eq,abs_sub_comm]
  refine lt_of_le_of_lt (mesh_bound G W (by positivity) he hd hD
    (R := R) (fun x hx y hy hxy => ?_)) ?_
  · rw [← Real.dist_eq]
    exact (hW x hx y hy (by rw [Real.dist_eq];exact hxy.trans_lt hn)).le
  have he' : R*(2*D*(t-s)+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

private theorem law_of_limit {F : ℕ → Path → ℝ} {f : Path → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hf : Measurable f)
    (hF : ∀ᶠ n in atTop, HasLaw (F n) ν wiener)
    (hm : ∀ n, Measurable (F n)) (ht : ∀ W, Tendsto (fun n => F n W) atTop (𝓝 (f W))) :
    HasLaw f ν wiener := by
  refine ⟨hf.aemeasurable,Measure.ext_of_charFun ?_⟩
  ext t : 1
  let e := fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I)
  have he : Continuous e := by unfold e;fun_prop
  have hn (x) : ‖e x‖ = 1 := by
    unfold e
    rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have h₁ : Tendsto (fun n => ∫ W, e (F n W) ∂wiener) atTop
      (𝓝 (∫ W, e (f W) ∂wiener)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun n => (he.measurable.comp (hm n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun W => (hn _).le
    · exact Eventually.of_forall fun W => he.continuousAt.tendsto.comp (ht W)
  have h₂ : Tendsto (fun n => ∫ W, e (F n W) ∂wiener) atTop
      (𝓝 (∫ x, e x ∂ν)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hF] with n h
    exact (h.integral_comp he.aestronglyMeasurable).symm
  rw [charFun_apply_real,charFun_apply_real]
  exact (integral_map hf.aemeasurable he.aestronglyMeasurable).trans
    (tendsto_nhds_unique h₁ h₂)

theorem increment_law (hs : 0 ≤ s) (hst : s ≤ t) :
    HasLaw (fun W => Z G W t - Z G W s)
      (gaussianReal 0 (time G t - time G s).toNNReal) wiener := by
  have hm := ContinuousMap.measurable_iff_eval.mp (Z_meas G)
  refine law_of_limit ((hm t).sub (hm s)) ?_ (fun _ => approx_meas ..)
    (approx_tendsto G hst)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he : mesh s ((t-s)/(n:ℝ)) n = t := by
    rw [mesh,mul_div_cancel₀ _ (by positivity),add_sub_cancel]
  simpa only [he] using approx_law G hs (div_nonneg (sub_nonneg.mpr hst)
    (Nat.cast_nonneg n)) n


/-- Reference process sampled at the variance clock. -/
def run (W : Path) : Path :=
  ⟨fun t => W (time G t), W.continuous.comp (time_cont G)⟩

theorem run_meas : Measurable (run G) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (time G t)

private theorem split_independent {a : ℝ} (ha : 0 ≤ a)
    {F : Path → Path} {J : Path → ℝ} (hf : Measurable F)
    (he : ∀ W, F (pastPath a W) = F W)
    {U : Path → ℝ} (hu : Measurable U) (hj : ∀ W, U (advance a W) = J W) :
    IndepFun F J wiener := by
  have h := (independent ha).comp hf hu
  rw [show F ∘ pastPath a = F from funext he,
      show U ∘ advance a = J from funext hj] at h
  exact h

theorem run_independent (hs : 0 ≤ s) (hst : s ≤ t) :
    IndepFun (pastPath s ∘ run G) (fun W => run G W t - run G W s) wiener := by
  refine split_independent (time_nonneg G hs) ((pastPath_meas s).comp (run_meas G))
    ?_ (ContinuousMap.measurable_eval (time G t - time G s)) ?_
  · intro W
    ext u
    have hm : min (max u 0) s ∈ Icc 0 s :=
      ⟨le_min (le_max_right _ _) hs,min_le_right ..⟩
    exact pastPath_eq W ⟨time_nonneg G hm.1,time_mono G hm.2⟩
  intro W
  simp only [advance,run,ContinuousMap.coe_mk,max_eq_left (sub_nonneg.mpr (time_mono G hst)),
    add_sub_cancel]

theorem Z_independent (hs : 0 ≤ s) (hst : s ≤ t) :
    IndepFun (pastPath s ∘ Z G) (fun W => Z G W t - Z G W s) wiener := by
  let U := fun W : Path => G.g t * W (t-s) - ∫ x in s..t, G.d x * W (x-s)
  have hu : Measurable U := by
    have h : Continuous (fun p : Path × ℝ => G.d p.2 * p.1 (p.2-s)) :=
      (G.cont.comp continuous_snd).mul (by fun_prop)
    unfold U intervalIntegral
    refine Measurable.sub (measurable_const.mul (ContinuousMap.measurable_eval _))
      (Measurable.sub ?_ ?_)
    all_goals exact (h.stronglyMeasurable.integral_prod_right').measurable
  refine split_independent hs ((pastPath_meas s).comp (Z_meas G)) ?_ hu ?_
  · intro W
    ext u
    let y := min (max u 0) s
    have hy : y ∈ Icc 0 s := ⟨le_min (le_max_right _ _) hs,min_le_right ..⟩
    change Z G (pastPath s W) y = Z G W y
    simp only [Z,ContinuousMap.coe_mk,pastPath_eq W hy,pastPath_eq W ⟨le_rfl,hs⟩]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hy.1] at hx
    rw [pastPath_eq W ⟨hx.1,hx.2.trans hy.2⟩]
  intro W
  have he (x : ℝ) (h : s ≤ x) : advance s W (x-s) = W x - W s := by
    simp only [advance,ContinuousMap.coe_mk,max_eq_left (sub_nonneg.mpr h),add_sub_cancel]
  unfold U
  rw [increment_eq,he t hst]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hst] at hx
  rw [he x hx.1]

private def kernel (s t : ℝ) (F : ℝ → ENNReal) (x : ℝ) :=
  ∫⁻ y, F (x+y) ∂gaussianReal 0 (time G t - time G s).toNNReal

private theorem kernel_meas (s t : ℝ) {F : ℝ → ENNReal} (hf : Measurable F) :
    Measurable (kernel G s t F) := by
  unfold kernel
  fun_prop

private theorem conditional {P : Path → Path} (hs : 0 ≤ s) (hm : Measurable P)
    (hl : HasLaw (fun W => P W t - P W s)
      (gaussianReal 0 (time G t - time G s).toNNReal) wiener)
    (hi : IndepFun (pastPath s ∘ P) (fun W => P W t - P W s) wiener)
    {U : Path → ENNReal} (hu : Measurable U) {F : ℝ → ENNReal} (hf : Measurable F) :
    (∫⁻ W, U (pastPath s (P W)) * F (P W t) ∂wiener) =
      ∫⁻ W, U (pastPath s (P W)) * kernel G s t F (P W s) ∂wiener := by
  let H := fun p : Path × ℝ => U p.1 * F (p.1 s + p.2)
  have hh : Measurable H := by unfold H;fun_prop
  have hp := hasLaw_map (P := wiener) ((pastPath_meas s).comp hm).aemeasurable
  have hj := IndepFun.hasLaw_prod hp hl hi
  have he := hj.lintegral_comp hh.aemeasurable
  rw [lintegral_prod H hh.aemeasurable] at he
  have hk : Measurable (fun W : Path => U W * kernel G s t F (W s)) :=
    hu.mul ((kernel_meas G s t hf).comp (ContinuousMap.measurable_eval _))
  have hv := hp.lintegral_comp hk.aemeasurable
  simp only [Function.comp_apply,H,pastPath_eq _ ⟨hs,le_rfl⟩,add_sub_cancel] at he hv
  rw [he,hv]
  refine lintegral_congr fun W => ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  rfl


open ScanFDD ScanChain

private theorem read_past {l : List Test} {a : ℝ} (ha : 0 ≤ a)
    (hl : ordered l a s) (W : Path) :
    observe l (pastPath s W) = observe l W := by
  induction l generalizing a with
  | nil => rfl
  | cons g l ih =>
    have hg := ha.trans hl.1.le
    rw [observe,observe,pastPath_eq W ⟨hg,(ScanMix.ordered_lt hl.2).le⟩,ih hg hl.2]

private theorem observations {l : List Test} (hl : ordered l 0 t)
    {F : ℝ → ENNReal} (hf : Measurable F) :
    (∫⁻ W, ENNReal.ofReal (observe l (Z G W)) * F (Z G W t) ∂wiener) =
      ∫⁻ W, ENNReal.ofReal (observe l (run G W)) * F (run G W t) ∂wiener := by
  induction l using List.reverseRecOn generalizing t F with
  | nil =>
    have ht : 0 < t := hl
    have h₁ := (increment_law G (le_refl 0) ht.le).lintegral_comp hf.aemeasurable
    have h₂ := (wiener_increment (s := time G 0) (time_nonneg G le_rfl)
      (time_mono G ht.le)).lintegral_comp hf.aemeasurable
    simp only [observe,ENNReal.ofReal_one,one_mul,Z_zero,sub_zero] at h₁ ⊢
    rw [h₁,← h₂]
    refine lintegral_congr_ae ?_
    filter_upwards [wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with W hw
    rw [time_zero,show W 0 = 0 from hw,sub_zero]
    rfl
  | append_singleton l g ih =>
    obtain ⟨hl',ht⟩ := ScanMix.ordered_last hl
    have hs := (ScanMix.ordered_lt hl').le
    let U := fun W : Path => ENNReal.ofReal (observe (l++[g]) W)
    have hu : Measurable U := (observe_meas
      (p := fun W : Path => fun u => W u) (fun _ => ContinuousMap.measurable_eval _) _).ennreal_ofReal
    have h₁ := conditional G hs (Z_meas G) (increment_law G hs ht.le)
      (Z_independent G hs ht.le) hu hf
    have h₂ := conditional G hs (run_meas G) (wiener_increment (time_nonneg G hs)
      (time_mono G ht.le)) (run_independent G hs ht.le) hu hf
    have he (W : Path) : U (pastPath g.time W) = U W := by
      simp only [U,ScanJoin.observe_append,read_past (le_refl 0) hl',observe,
        pastPath_eq W ⟨hs,le_rfl⟩]
    simp_rw [he] at h₁ h₂
    have hi := ih hl' (F := fun x => ENNReal.ofReal (g.value x) * kernel G g.time t F x)
      (g.meas.ennreal_ofReal.mul (kernel_meas G g.time t hf))
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    simpa only [U,ScanJoin.observe_append,observe,mul_one,
      ENNReal.ofReal_mul (observe_range l _).1,mul_assoc] using hi

/-- On every compact interval the integral process has precisely the
path law of Brownian motion at the variance clock. The weight can
change sign or vanish on an interval. -/
theorem time_change {T : ℝ} (hT : 0 < T) :
    wiener.map (ScanExtend.restrict T ∘ Z G) =
      wiener.map (ScanExtend.restrict T ∘ run G) := by
  rw [← Measure.map_map (ScanExtend.restrict_meas T) (Z_meas G),
    ← Measure.map_map (ScanExtend.restrict_meas T) (run_meas G)]
  have hp {f : Path → Path} (hm : Measurable f) : IsProbabilityMeasure (wiener.map f) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have := hp (Z_meas G)
  have := hp (run_meas G)
  refine ScanExtend.path_law hT fun l hl => ?_
  have hu := (observe_meas (p := fun W : Path => fun u => W u)
    (fun _ => ContinuousMap.measurable_eval _) l).ennreal_ofReal
  rw [lintegral_map hu (Z_meas G),lintegral_map hu (run_meas G)]
  simpa only [mul_one] using observations G hl (F := fun _ => 1) measurable_const

end OracleCount.Penalised.Extreme.Fast.ScanClock
