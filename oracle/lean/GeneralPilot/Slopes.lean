module

public import GeneralPilot.Interpolate

/-! # Local slope bounds for accurate splines

A linear spline on about n^{1/3} cells that satisfies (R) also satisfies (D). Split the slope
error at the nodal interpolant a of f. The part a' - f' is deterministic and tends to zero in
L². The part v' with v = g - a is constant on cells, and the squares of its slopes are
controlled by n^{2/3}‖v‖². -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot
variable {J : ℕ} {f : ℝ → ℝ} {d : ℝ}

/-- The slope of the spline with coefficients e on the cell i. -/
def cellSlope (J : ℕ) (e : ℕ → ℝ) (i : ℕ) : ℝ := J * (e (i+1) - e i)

/-- The points within d of the cell i. -/
def cellNbhd (J : ℕ) (d : ℝ) (i : ℕ) : Set ℝ := Icc ((i:ℝ) / J - d) (((i:ℝ) + 1) / J + d)

/-- The sum of the squared slopes over all cells within d of x. -/
def windowSq (J : ℕ) (d : ℝ) (e : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range J, (cellNbhd J d i).indicator (fun _ => cellSlope J e i ^ 2) x

theorem windowSq_nonneg (J : ℕ) (d : ℝ) (e : ℕ → ℝ) (x : ℝ) : 0 ≤ windowSq J d e x :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => sq_nonneg _) _

/-- Joint measurability in a parameter and the point. -/
theorem windowSq_meas {Ω : Type*} [MeasurableSpace Ω] {e : Ω → ℕ → ℝ}
    (he : ∀ i, Measurable fun ω => e ω i) (J : ℕ) (d : ℝ) :
    Measurable fun p : Ω × ℝ => windowSq J d (e p.1) p.2 := by
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable fun p : Ω × ℝ => cellSlope J (e p.1) i ^ 2 :=
    ((((he (i+1)).sub (he i)).const_mul (J:ℝ)).pow_const 2).comp measurable_fst
  exact h1.indicator (s := Prod.snd ⁻¹' cellNbhd J d i) (measurable_snd measurableSet_Icc)

/-- A slope at y is seen from every x within d of y. -/
theorem slope_sq_le_window (hJ : 0 < J) (e : ℕ → ℝ) {x y : ℝ} (hy : y ∈ Icc (0:ℝ) 1)
    (hxy : |y - x| ≤ d) : cellSlope J e (meshTag J y) ^ 2 ≤ windowSq J d e x := by
  obtain ⟨hi, h1, h2⟩ := meshTag_mem hJ hy
  have h3 := (cell_mem hJ).mpr ⟨h1, h2⟩
  have hx : x ∈ cellNbhd J d (meshTag J y) :=
    ⟨by linarith [h3.1, (abs_le.mp hxy).2], by linarith [h3.2, (abs_le.mp hxy).1]⟩
  have h := Finset.single_le_sum (s := Finset.range J)
    (f := fun i => (cellNbhd J d i).indicator (fun _ => cellSlope J e i ^ 2) x)
    (fun _ _ => indicator_nonneg (fun _ _ => sq_nonneg _) _) (Finset.mem_range.mpr hi)
  rw [indicator_of_mem hx] at h
  exact h

theorem windowSq_integrable (J : ℕ) (d : ℝ) (e : ℕ → ℝ) :
    Integrable (windowSq J d e) unitVol := by
  unfold unitVol
  exact integrable_finsetSum _ fun i _ =>
    (integrable_const _).indicator measurableSet_Icc

/-- The integral of the window sum is at most the cell length plus 2d, times 12 J³‖v‖². -/
theorem windowSq_integral_le (hJ : 0 < J) (hd : 0 ≤ d) (e : ℕ → ℝ) :
    ∫ x, windowSq J d e x ∂unitVol ≤
      (1 / J + 2 * d) * (12 * (J:ℝ) ^ 3 * ∫ x in (0:ℝ)..1, hatSum J e x ^ 2) := by
  have hw : 0 ≤ 1 / (J:ℝ) + 2 * d := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_slope_sq_le hJ e) hw)
  have hi (i : ℕ) : Integrable ((cellNbhd J d i).indicator fun _ => cellSlope J e i ^ 2)
      (volume.restrict (Ioc (0:ℝ) 1)) := (integrable_const _).indicator measurableSet_Icc
  unfold windowSq unitVol
  rw [integral_finsetSum _ fun i _ => hi i, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm : MeasurableSet (cellNbhd J d i) := measurableSet_Icc
  rw [integral_indicator_const _ hm, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hr : (volume.restrict (Ioc (0:ℝ) 1)).real (cellNbhd J d i) ≤
      volume.real (cellNbhd J d i) :=
    ENNReal.toReal_mono measure_Icc_lt_top.ne (Measure.restrict_apply_le _ _)
  refine hr.trans ?_
  rw [cellNbhd, Real.volume_real_Icc]
  refine max_le (le_of_eq ?_) hw
  ring

/-! ### Small integrals of clipped functions -/

theorem sq_integral_unit_le {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1)
    (h2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 1) :
    (∫ x in (0:ℝ)..1, u x) ^ 2 ≤ ∫ x in (0:ℝ)..1, u x ^ 2 := by
  simpa using integral_cauchy zero_lt_one hu h2

/-- The clipped root of the window sum, by Cauchy and Schwarz. -/
theorem clip_window_sq_le (J : ℕ) (d : ℝ) (e : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, min 1 √(windowSq J d e x)) ^ 2 ≤ ∫ x, windowSq J d e x ∂unitVol := by
  have hm : Measurable (windowSq J d e) :=
    (windowSq_meas (Ω := Unit) (e := fun _ => e) (fun _ => measurable_const) J d).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  have hg : Measurable fun x => min 1 √(windowSq J d e x) := measurable_const.min hm.sqrt
  have hb (x : ℝ) : 0 ≤ min 1 √(windowSq J d e x) := le_min zero_le_one (Real.sqrt_nonneg _)
  have h1 : IntervalIntegrable (fun x => min 1 √(windowSq J d e x)) volume 0 1 := by
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun hg.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_of_nonneg (hb x), norm_one]
    exact min_le_left _ _
  have h2 : IntervalIntegrable (fun x => (min 1 √(windowSq J d e x)) ^ 2) volume 0 1 := by
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun (hg.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [norm_pow, Real.norm_of_nonneg (hb x), norm_one]
    exact pow_le_one₀ (hb x) (min_le_left _ _)
  have hW : IntervalIntegrable (windowSq J d e) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (windowSq_integrable J d e)
  refine (sq_integral_unit_le h1 h2).trans ?_
  rw [unitVol, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_mono_on zero_le_one h2 hW fun x _ => ?_
  calc (min 1 √(windowSq J d e x)) ^ 2 ≤ √(windowSq J d e x) ^ 2 :=
        pow_le_pow_left₀ (hb x) (min_le_right _ _) 2
    _ = _ := Real.sq_sqrt (windowSq_nonneg _ _ _ _)

/-! ### The spline minus the interpolant -/

theorem hatSum_coef_sub (J : ℕ) (c e : ℕ → ℝ) (x : ℝ) :
    hatSum J (c - e) x = hatSum J c x - hatSum J e x := by
  simp only [hatSum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The coefficients of the spline minus the interpolant of f. -/
def diffCoef (J : ℕ) (f : ℝ → ℝ) (c : ℕ → ℝ) : ℕ → ℝ := c - fun i : ℕ => f ((i:ℝ) / J)

theorem diff_sq_le (hf : ContinuousOn f (Icc 0 1)) (J : ℕ) (c : ℕ → ℝ) :
    ∫ x in (0:ℝ)..1, hatSum J (diffCoef J f c) x ^ 2 ≤
      2 * sqDist (hatSum J c) f + 2 * sqDist (nodal J f) f := by
  have hi (e : ℕ → ℝ) : IntervalIntegrable (fun x => (hatSum J e x - f x) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ((hatSum_cont J e).continuousOn.sub hf).pow 2
  rw [sqDist, sqDist, nodal, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi c).const_mul 2) ((hi _).const_mul 2)]
  refine intervalIntegral.integral_mono_on zero_le_one (hatSum_sq_integrable J _ 0 1)
    (((hi c).const_mul 2).add ((hi _).const_mul 2)) fun x _ => ?_
  rw [diffCoef, hatSum_coef_sub]
  nlinarith [sq_nonneg ((hatSum J c x - f x) +
    (hatSum J (fun i : ℕ => f ((i:ℝ) / J)) x - f x))]

/-- The slope error splits into the interpolation part and the cell slope of the difference. -/
theorem slope_split (hJ : 0 < J) (f : ℝ → ℝ) (c : ℕ → ℝ) : ∀ᵐ x ∂unitVol,
    |deriv (hatSum J c) x - deriv f x| ≤ |deriv (nodal J f) x - deriv f x| +
      |cellSlope J (diffCoef J f c) (meshTag J x)| := by
  filter_upwards [hatSum_deriv_ae hJ] with x hx
  have e : deriv (hatSum J c) x - deriv f x = (deriv (nodal J f) x - deriv f x) +
      cellSlope J (diffCoef J f c) (meshTag J x) := by
    rw [nodal, (hx c).deriv, (hx _).deriv, cellSlope, diffCoef]
    simp only [Pi.sub_apply]
    ring
  rw [e]
  exact abs_add_le _ _

/-- The finite bound used for (D): J of order T and windows of radius 1/T. -/
theorem clip_window_bound (hf : ContinuousOn f (Icc 0 1)) {T : ℝ} (hT : 0 < T)
    (h1 : T / 2 ≤ J) (h2 : (J:ℝ) ≤ 2 * T) (c : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, min 1 √(windowSq J T⁻¹ (diffCoef J f c) x)) ^ 2 ≤
      480 * (T ^ 2 * sqDist (hatSum J c) f) + 480 * (T ^ 2 * sqDist (nodal J f) f) := by
  have hJ' : (0:ℝ) < J := by linarith
  have hJ : 0 < J := by exact_mod_cast hJ'
  refine (clip_window_sq_le J _ _).trans
    ((windowSq_integral_le hJ (inv_pos.mpr hT).le _).trans ?_)
  have hv := diff_sq_le hf J c
  set V := ∫ x in (0:ℝ)..1, hatSum J (diffCoef J f c) x ^ 2
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have h3 : (1 / J + 2 * T⁻¹) * (12 * (J:ℝ) ^ 3 * V) = 12 * (J ^ 2 + 2 * (J ^ 3 / T)) * V := by
    field_simp
  have h4 : (J:ℝ) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
  have h5 : (J:ℝ) ^ 3 / T ≤ 8 * T ^ 2 := by
    rw [div_le_iff₀ hT]
    calc (J:ℝ) ^ 3 ≤ (2 * T) ^ 3 := by gcongr
      _ = _ := by ring
  rw [h3]
  calc 12 * ((J:ℝ) ^ 2 + 2 * (J ^ 3 / T)) * V ≤ 240 * T ^ 2 * V :=
        mul_le_mul_of_nonneg_right (by linarith) hV
    _ ≤ 240 * T ^ 2 * (2 * sqDist (hatSum J c) f + 2 * sqDist (nodal J f) f) := by gcongr
    _ = _ := by ring

/-! ### Condition (D) -/

/-- L² convergence of the slopes of the interpolant gives L¹ convergence. -/
theorem slope_tendsto_L1 (h : H1Density f) :
    Tendsto (fun J : ℕ => ∫ x in (0:ℝ)..1, |deriv (nodal J f) x - deriv f x|)
      atTop (𝓝 0) := by
  have h1 := (slope_tendsto h.ac h.sq).sqrt
  rw [Real.sqrt_zero] at h1
  refine squeeze_zero
    (fun J => intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _)
    (fun J => ?_) h1
  have hi : IntervalIntegrable (fun x => |deriv (nodal J f) x - deriv f x|) volume 0 1 :=
    ((hatSum_ac J _ 0 1).intervalIntegrable_deriv.sub
    h.ac.intervalIntegrable_deriv).abs
  have hs : IntervalIntegrable (fun x => |deriv (nodal J f) x - deriv f x| ^ 2) volume 0 1 := by
    simpa only [sq_abs] using slope_sq_integrable h.ac h.sq J
  refine Real.le_sqrt_of_sq_le ?_
  have := sq_integral_unit_le hi hs
  simp only [sq_abs] at this
  exact this

theorem spline_size {J : ℕ → ℕ}
    (hJ : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/2 ≤ J n ∧ (J n:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ)) :
    Tendsto J atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)/2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _ (hJ.mono fun _ h => h.1) h1)

/-- The clipped window integral is small in probability, by Markov. -/
theorem window_small (h : H1Density f) {J : ℕ → ℕ}
    (hJ : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/2 ≤ J n ∧ (J n:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ))
    {c : ∀ n : ℕ, (Fin n → ℝ) → ℕ → ℝ}
    (hR : PilotRisk f fun n X => hatSum (J n) (c n X)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | ε ≤ ∫ x in (0:ℝ)..1,
      min 1 √(windowSq (J n) ((n:ℝ)^(-(1/3):ℝ)) (diffCoef (J n) f (c n X)) x)}) atTop (𝓝 0) := by
  have hprob := h.prob
  have hfc : ContinuousOn f (Icc 0 1) := by simpa using h.ac.continuousOn
  have hN : Tendsto (fun n => ((J n:ℕ):ℝ) ^ 2 * sqDist (nodal (J n) f) f) atTop (𝓝 0) :=
    (nodal_error h.ac h.sq).comp (spline_size hJ)
  have hlim := ((hR.lim.const_mul (480:ℝ)).add (hN.const_mul (1920:ℝ))).div_const (ε ^ 2)
  simp only [mul_zero, add_zero, zero_div] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hJ, hR.int, eventually_gt_atTop 0] with n hn hint hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := Real.rpow_pos_of_pos hn' _
  have hT2 : (n:ℝ)^(2/3:ℝ) = T ^ 2 := by
    rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hn'.le]; norm_num
  have hTi : (n:ℝ)^(-(1/3):ℝ) = T⁻¹ := Real.rpow_neg hn'.le _
  set a := sqDist (nodal (J n) f) f
  have ha : 0 ≤ a := sqDist_nonneg _ _
  let F (X : Fin n → ℝ) : ℝ := 480 * (T ^ 2 * sqDist (hatSum (J n) (c n X)) f) + 480 * (T ^ 2 * a)
  have hF0 (X) : 0 ≤ F X := by
    have := sqDist_nonneg (hatSum (J n) (c n X)) f
    positivity
  have hFi : Integrable F (sampleLaw f n) :=
    ((hint.const_mul (T ^ 2)).const_mul 480).add (integrable_const _)
  have hE : ∫ X, F X ∂sampleLaw f n =
      480 * (T ^ 2 * ∫ X, sqDist (hatSum (J n) (c n X)) f ∂sampleLaw f n) + 480 * (T ^ 2 * a) := by
    rw [integral_add ((hint.const_mul (T ^ 2)).const_mul 480) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const]
    simp
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hF0) hFi (ε ^ 2)
  have hsub : {X | ε ≤ ∫ x in (0:ℝ)..1,
      min 1 √(windowSq (J n) ((n:ℝ)^(-(1/3):ℝ)) (diffCoef (J n) f (c n X)) x)} ⊆
      {X | ε ^ 2 ≤ F X} := by
    intro X hX
    rw [mem_ofPred_eq, hTi] at hX
    exact (pow_le_pow_left₀ hε.le hX 2).trans (clip_window_bound hfc hT hn.1 hn.2 (c n X))
  have h4 : T ^ 2 ≤ 4 * (J n:ℝ) ^ 2 := by nlinarith [hn.1]
  rw [le_div_iff₀ (by positivity), hT2, mul_comm]
  calc ε ^ 2 * _ ≤ ε ^ 2 * (sampleLaw f n).real {X | ε ^ 2 ≤ F X} := by
        exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)
    _ ≤ _ := hM
    _ ≤ _ := by
      rw [hE]
      nlinarith [mul_le_mul_of_nonneg_right h4 ha]

/-- **Accurate splines have good slopes.** If a linear spline on J_n cells, with J_n between
n^{1/3}/2 and 2n^{1/3}, satisfies (R), then it satisfies (D). -/
theorem slopeClose_of_spline {f : ℝ → ℝ} (h : H1Density f) {J : ℕ → ℕ}
    (hJ : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/2 ≤ J n ∧ (J n:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ))
    {c : ∀ n : ℕ, (Fin n → ℝ) → ℕ → ℝ} (hc : ∀ n i, Measurable fun X => c n X i)
    (hR : PilotRisk f fun n X => hatSum (J n) (c n X)) :
    SlopeClose f fun n X => hatSum (J n) (c n X) := by
  have hsize := spline_size hJ
  refine ⟨fun n x => |deriv (nodal (J n) f) x - deriv f x|,
    fun n X x => |cellSlope (J n) (diffCoef (J n) f (c n X)) (meshTag (J n) x)|,
    fun n X x => √(windowSq (J n) ((n:ℝ)^(-(1/3):ℝ)) (diffCoef (J n) f (c n X)) x), ?_⟩
  exact {
    ac := fun n X => hatSum_ac _ _ _ _
    r_nonneg := fun _ _ => abs_nonneg _
    r_int := fun n => ((hatSum_ac (J n) _ 0 1).intervalIntegrable_deriv.sub
      h.ac.intervalIntegrable_deriv).abs
    r_lim := (slope_tendsto_L1 h).comp hsize
    ν_nonneg := fun _ _ _ => abs_nonneg _
    bound := (hsize.eventually_gt_atTop 0).mono fun n hn X => slope_split hn f (c n X)
    W_nonneg := fun _ _ _ => Real.sqrt_nonneg _
    W_meas := fun n => (windowSq_meas (fun i => (hc n i).sub_const _) (J n) _).sqrt
    window := (hsize.eventually_gt_atTop 0).mono fun n hn X x _ y hy hxy =>
      Real.abs_le_sqrt (slope_sq_le_window hn _ hy hxy)
    small := fun ε hε => window_small h hJ hR hε }

end OracleCount.GeneralPilot
