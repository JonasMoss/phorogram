module
public import Penalised.EdgeLimit
import Mathlib.Tactic

/-! # The best width and price for one density

The limit of the scaled risk at width c n^(-1/3) and price p is an average over [0,1] of the loss
C(θ,p) per unit of length for Brownian motion with slope θ and least width one. By scaling this is
at least K ∫ (f|f'|)^(2/3), where K is the least loss for slope one over all widths and prices. If
|f'|/√f is constant, as for f = 3x², the best width and price give equality. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised
open Local

/-! ### The sign of the slope does not matter -/

/-- Minus the path, from 0 on. -/
def flip (W : Path) : Path := ⟨fun s => -(W (max s 0) - W 0), by fun_prop⟩

theorem flip_law : MeasurePreserving flip wiener wiener := by
  constructor
  · refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    simp only [flip, ContinuousMap.coe_mk]
    fun_prop
  refine Eq.trans (Measure.map_congr ?_) (scaledPath_map wiener_brownian.neg (le_refl (0:ℝ)) one_pos)
  filter_upwards with W
  have hc : Continuous (fun t => clock (-fun s : NNReal => fun X : Path => X s) 0 1 t W) := by
    unfold clock
    simp only [Pi.neg_apply]
    fun_prop
  ext t
  rw [scaledPath, dite_eq_left hc]
  simp [clock, flip, Real.coe_toNNReal']
  ring

theorem cost_neg (W : Path) (θ p q : ℝ) : cost (-W) (-θ) p q = cost W θ p q := by
  funext e
  simp only [cost, bias, noise, cross, neg_apply, intervalIntegral.integral_neg]
  ring

theorem value_neg (θ p q : ℝ) (n : ℕ) (W : Path) : value (-θ) p q n (-W) = value θ p q n W := by
  apply le_antisymm
  · obtain ⟨l, h, he⟩ := attained θ p q n W
    exact (value_le _ _ _ _ h).trans_eq (by rw [cost_neg, he])
  · obtain ⟨l, h, he⟩ := attained (-θ) p q n (-W)
    exact (value_le _ _ _ _ h).trans_eq (by rw [he, cost_neg])

theorem mean_neg (θ : ℝ) {p q : ℝ} (hq : |q| ≤ 1/2) (n : ℕ) : mean (-θ) p q n = mean θ p q n := by
  have h := integral_map (μ := wiener) flip_law.measurable.aemeasurable (f := value (-θ) p q n)
    (value_measurable _ _ _ _).aestronglyMeasurable
  rw [flip_law.map_eq] at h
  have e (W : Path) : flip W = -(shift 0 W) := by ext s; simp [flip, shift]
  rw [mean, h]
  simp_rw [e, value_neg]
  exact integral_shift 0 (value_int_signed θ p hq n)

theorem lossConstant_neg (θ p : ℝ) : lossConstant (-θ) p = lossConstant θ p := by
  have hq : ∀ᶠ q : ℝ in 𝓝 0, |q| ≤ 1/2 :=
    (continuous_abs.continuousAt.tendsto.eventually_lt_const
      (show |(0:ℝ)| < 1/2 by norm_num)).mono fun _ h => h.le
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hq] with q h
  simp only [H, mean_neg θ h]

theorem lossConstant_abs (θ p : ℝ) : lossConstant |θ| p = lossConstant θ p := by
  rcases abs_choice θ with h | h <;> rw [h]
  exact lossConstant_neg θ p

/-! ### The constant for slope one -/

/-- R(δ,p): the loss per unit of length for Brownian motion with slope one, least width δ and
price p. Scaling to least width one gives the slope δ^(3/2). -/
def unitRisk (δ p : ℝ) : ℝ := lossConstant (δ^(3/2:ℝ)) p / δ

/-- K: its least value over all widths and prices. -/
def bestUnitRisk : ℝ := ⨅ z : {z : ℝ × ℝ // 0 < z.1 ∧ 0 ≤ z.2}, unitRisk z.1.1 z.1.2

theorem unitRisk_nonneg {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) : 0 ≤ unitRisk δ p :=
  div_nonneg (lossConstant_bounds _ hp).1 hδ.le

theorem bestUnitRisk_le {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) : bestUnitRisk ≤ unitRisk δ p :=
  ciInf_le (f := fun z : {z : ℝ × ℝ // 0 < z.1 ∧ 0 ≤ z.2} => unitRisk z.1.1 z.1.2)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact unitRisk_nonneg z.2.1 z.2.2⟩ ⟨(δ, p), hδ, hp⟩

variable {f : ℝ → ℝ} {c p x : ℝ}

/-- One point: width c and slope f' count as width δ = c (f'²/f)^(1/3) and slope one. -/
theorem edgeTarget_scale (hc : 0 < c) (h0 : 0 < f x) (h1 : deriv f x ≠ 0) :
    edgeTarget f c p x = (f x * |deriv f x|)^(2/3:ℝ) *
      unitRisk (c * (|deriv f x| / √(f x))^(2/3:ℝ)) p := by
  have hd : 0 < |deriv f x| := abs_pos.mpr h1
  have hs : 0 < √(f x) := Real.sqrt_pos.mpr h0
  have e1 : (c * (|deriv f x| / √(f x))^(2/3:ℝ))^(3/2:ℝ) = |localSlope f c x| := by
    rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul (by positivity), localSlope, abs_div,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity : 0 ≤ c^(3/2:ℝ))]
    norm_num; ring
  have e2 : (f x * |deriv f x|)^(2/3:ℝ) = f x * (|deriv f x| / √(f x))^(2/3:ℝ) := by
    have h : f x * |deriv f x| = f x^(3/2:ℝ) * (|deriv f x| / √(f x)) := by
      rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add h0, Real.rpow_one, ← Real.sqrt_eq_rpow]
      field_simp
    rw [h, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h0.le]
    norm_num
  rw [unitRisk, e1, lossConstant_abs, e2, edgeTarget]
  have : 0 < (|deriv f x| / √(f x))^(2/3:ℝ) := by positivity
  field_simp

theorem edgeTarget_ge (hc : 0 < c) (hp : 0 ≤ p) (h0 : 0 ≤ f x) :
    bestUnitRisk * (f x * |deriv f x|)^(2/3:ℝ) ≤ edgeTarget f c p x := by
  rcases h0.eq_or_lt with h | h0
  · simp [edgeTarget, ← h, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  by_cases h1 : deriv f x = 0
  · rw [h1, abs_zero, mul_zero, Real.zero_rpow (by norm_num), mul_zero]
    exact div_nonneg (mul_nonneg h0.le (lossConstant_bounds _ hp).1) hc.le
  · rw [edgeTarget_scale hc h0 h1, mul_comm]
    have : 0 < |deriv f x| := abs_pos.mpr h1
    have : 0 < √(f x) := Real.sqrt_pos.mpr h0
    gcongr
    exact bestUnitRisk_le (by positivity) hp

theorem best_nonneg : 0 ≤ bestUnitRisk := Real.iInf_nonneg fun z => unitRisk_nonneg z.2.1 z.2.2

/-- **No width or price beats K ∫ (f|f'|)^(2/3).** -/
theorem miseConstant_ge (hf : H1Density f) (hc : 0 < c) (hp : 0 ≤ p) :
    bestUnitRisk * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) ≤ miseConstant f c p := by
  rw [← intervalIntegral.integral_const_mul, miseConstant, profileLoss, ← integral_div,
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_mono_of_nonneg ?_ ((profileLoss_int hf c hp).div_const c) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg best_nonneg (Real.rpow_nonneg
      (mul_nonneg (hf.nonneg x (Ioc_subset_Icc_self hx)) (abs_nonneg _)) _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact edgeTarget_ge hc hp (hf.nonneg x (Ioc_subset_Icc_self hx))

/-- The least limiting risk over all widths c n^(-1/3) and fixed prices p. -/
def bestMise (f : ℝ → ℝ) : ℝ :=
  ⨅ z : {z : ℝ × ℝ // 0 < z.1 ∧ 0 ≤ z.2}, miseConstant f z.1.1 z.1.2

instance : Nonempty {z : ℝ × ℝ // 0 < z.1 ∧ 0 ≤ z.2} := ⟨⟨(1, 0), one_pos, le_rfl⟩⟩

theorem bestMise_ge (hf : H1Density f) :
    bestUnitRisk * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) ≤ bestMise f :=
  le_ciInf fun z => miseConstant_ge hf z.2.1 z.2.2

/-- **Equality** if |f'| = s √f with a constant s > 0. -/
theorem bestMise_eq (hf : H1Density f) {s : ℝ} (hs : 0 < s)
    (h : ∀ x ∈ Ioc (0:ℝ) 1, 0 < f x ∧ |deriv f x| = s * √(f x)) :
    bestMise f = bestUnitRisk * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  refine le_antisymm ?_ (bestMise_ge hf)
  set I := ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    Real.rpow_nonneg (mul_nonneg (hf.nonneg x hx) (abs_nonneg _)) _
  have hu : 0 < s^(2/3:ℝ) := by positivity
  rw [mul_comm, bestUnitRisk, Real.mul_iInf_of_nonneg hI]
  refine le_ciInf fun z => ?_
  have hc : 0 < z.1.1 / s^(2/3:ℝ) := div_pos z.2.1 hu
  have hb : BddBelow (range fun z : {z : ℝ × ℝ // 0 < z.1 ∧ 0 ≤ z.2} =>
      miseConstant f z.1.1 z.1.2) := ⟨_, by rintro _ ⟨y, rfl⟩; exact miseConstant_ge hf y.2.1 y.2.2⟩
  refine (ciInf_le hb ⟨(z.1.1 / s^(2/3:ℝ), z.1.2), hc, z.2.2⟩).trans_eq ?_
  change miseConstant f (z.1.1 / s^(2/3:ℝ)) z.1.2 = I * unitRisk z.1.1 z.1.2
  rw [miseConstant, profileLoss, ← integral_div, ← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  obtain ⟨h0, h1⟩ := h x hx
  have h2 : 0 < √(f x) := Real.sqrt_pos.mpr h0
  have h3 : deriv f x ≠ 0 := fun e => by
    rw [e, abs_zero] at h1; exact (mul_pos hs h2).ne h1
  have e := edgeTarget_scale (p := z.1.2) hc h0 h3
  rw [show |deriv f x| / √(f x) = s by rw [h1]; field_simp, div_mul_cancel₀ _ hu.ne'] at e
  exact e

/-- The density 3x². -/
theorem square_h1 : H1Density (fun x => 3*x^2) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => 3*x^2) (6*x) x := by
    convert (hasDerivAt_pow 2 x).const_mul 3 using 1; norm_num; ring
  have hd' : deriv (fun x : ℝ => 3*x^2) = fun x => 6*x := funext fun x => (hd x).deriv
  refine ⟨?_, ?_, fun x _ => by positivity, ?_⟩
  · have hl : LipschitzOnWith 6 (fun x : ℝ => 3*x^2) (uIcc 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [uIcc_of_le zero_le_one] at hx hy
      have h1 : |x+y| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
      rw [Real.dist_eq, Real.dist_eq, show 3*x^2-3*y^2 = 3*((x+y)*(x-y)) by ring, abs_mul, abs_mul]
      norm_num
      nlinarith [abs_nonneg (x-y)]
    exact hl.absolutelyContinuousOnInterval
  · rw [hd']; exact (by fun_prop : Continuous fun x : ℝ => (6*x)^2).intervalIntegrable _ _
  · rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num

/-- For f = 3x² the best constant is K ∫ (f|f'|)^(2/3) = 12^(1/3) K. -/
theorem square_best : bestMise (fun x => 3*x^2) =
      bestUnitRisk * ∫ x in (0:ℝ)..1, ((3*x^2) * |deriv (fun x : ℝ => 3*x^2) x|)^(2/3:ℝ) := by
  refine bestMise_eq square_h1 (s := 6/√3) (by positivity) fun x hx => ⟨by have := hx.1; positivity, ?_⟩
  have hd : HasDerivAt (fun x : ℝ => 3*x^2) (6*x) x := by
    convert (hasDerivAt_pow 2 x).const_mul 3 using 1; norm_num; ring
  have h3 : 0 < √(3:ℝ) := by positivity
  rw [hd.deriv, abs_of_pos (by linarith [hx.1]), Real.sqrt_mul (by norm_num), Real.sqrt_sq hx.1.le]
  field_simp

/-- **For the rule computed from the sample.** At every width c n^(-1/3) and every fixed price the
limit of the scaled risk is at least K ∫ (f|f'|)^(2/3). -/
theorem estimator_mise_ge (hf : H1Density f) {δ : ℝ} {w : ℕ → ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hd : 0 < δ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c)) :
    ∃ r, Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * mise f (estimator n (w n) p δ)) atTop (𝓝 r) ∧
      bestUnitRisk * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) ≤ r :=
  ⟨_, estimator_mise_limit hf hc hp hd hw, miseConstant_ge hf hc hp⟩

end OracleCount.Penalised
