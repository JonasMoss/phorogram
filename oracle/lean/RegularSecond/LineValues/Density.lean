module

public import RegularSecond.LineValues.Limit
public import RegularSecond.LineFormula.Interface

/-! # The densities on ℝ and on [0,∞)

On [0,∞) the function F is constant on the left of 1 and the density is F restricted to [0,∞). For
grids with origin 0 the restriction does not change the bias. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues
open LineFormula

/-- The shape of the starting density. -/
structure Shape (Ω : Set ℝ) (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  nonneg : ∀ x, 0 ≤ u x
  one : ∀ x ∈ Icc (-1:ℝ) 1, u x = 1
  right : ∀ x, 2 ≤ x → u x = 0
  left : (∀ x ≤ -2, u x = 0) ∨ ∀ x ≤ 0, u x = 1
  out : ∀ x ∉ Ω, x < 0 ∧ ∀ y ≤ 0, u y = 1
  supp : ∀ x ∈ Ω, 2 < |x| → u x = 0

theorem exists_shape {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) : ∃ u, Shape Ω u := by
  have s1 (x : ℝ) (hx : x ≤ 1) : smoothTransition (2 - x) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  have s0 (x : ℝ) (hx : 2 ≤ x) : smoothTransition (2 - x) = 0 :=
    smoothTransition.zero_of_nonpos (by linarith)
  have c1 : ContDiff ℝ ∞ fun x : ℝ => smoothTransition (2 - x) :=
    smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  rcases hΩ with rfl | rfl
  · refine ⟨fun x => smoothTransition (2 - x) * smoothTransition (2 - -x), c1.mul (c1.comp contDiff_neg),
      fun x => mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _), fun x hx => ?_,
      fun x hx => ?_, .inl fun x hx => ?_, fun x hx => absurd (mem_univ x) hx, fun x _ hx => ?_⟩
    · simp only [s1 x hx.2, s1 (-x) (by linarith [hx.1]), mul_one]
    · simp only [s0 x hx, zero_mul]
    · simp only [s0 (-x) (by linarith), mul_zero]
    · rcases lt_abs.mp hx with h | h
      · simp only [s0 x h.le, zero_mul]
      · simp only [s0 (-x) h.le, mul_zero]
  · refine ⟨fun x => smoothTransition (2 - x), c1, fun x => smoothTransition.nonneg _,
      fun x hx => s1 x hx.2, s0, .inr fun x hx => s1 x (by linarith), fun x hx =>
      ⟨not_le.mp hx, fun y hy => s1 y (by linarith)⟩, fun x hx h => ?_⟩
    rw [abs_of_nonneg hx] at h
    exact s0 x h.le

variable {Ω : Set ℝ} {u : ℝ → ℝ} {c : ℝ}

theorem Shape.base (H : Shape Ω u) (hc : 0 < c) :
    Base (fun x => c * u x) (fun x => c * deriv u x) c := by
  have hd (x : ℝ) : HasDerivAt u (deriv u x) x := (H.smooth.differentiable (by simp) x).hasDerivAt
  have hd2 : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp H.smooth).2
  have far (x : ℝ) (hx : 2 < |x|) : deriv u x = 0 := by
    have loc {k : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 x) (h : ∀ y ∈ S, u y = k) : deriv u x = 0 :=
      (hd x).unique ((hasDerivAt_const x k).congr_of_eventuallyEq
        (by filter_upwards [hS] with y hy using h y hy))
    rcases lt_abs.mp hx with h | h
    · exact loc (Ici_mem_nhds h) H.right
    · rcases H.left with k | k
      · exact loc (Iic_mem_nhds (by linarith : x < -2)) k
      · exact loc (Iic_mem_nhds (by linarith : x < 0)) k
  have hcs : HasCompactSupport (deriv u) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -2) (b := 2)) fun x hx => by
      by_contra hk
      exact hx (far x (by by_contra h2; exact hk (abs_le.mp (not_lt.mp h2))))
  obtain ⟨L, hL⟩ := (hd2.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport hcs (by simp)
  have S : Smooth (fun x => c * u x) fun x => c * deriv u x := by
    refine ⟨fun x => (hd x).const_mul c, ⟨c * L, by positivity, fun x y => ?_⟩, 2, two_pos,
      fun x hx => by rw [far x hx, mul_zero]⟩
    rw [← mul_sub, abs_mul, abs_of_pos hc, mul_assoc]
    gcongr
    simpa [Real.dist_eq] using hL.dist_le_mul x y
  refine ⟨S, ?_, fun x hx => by simp only [H.one x hx, mul_one], hc⟩
  have h0 : 0 ≤ ∫ x, (c * deriv u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine h0.lt_of_ne fun h => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (memLp_of_supp S.cont' (R := 2) fun x hx => by rw [far x hx, mul_zero]).integrable_sq).mp h.symm
  have h2 := (Continuous.ae_eq_iff_eq volume (S.cont'.pow 2) continuous_zero).mp h1
  have h3 (x : ℝ) : deriv u x = 0 := by
    have := congrFun h2 x
    simpa [hc.ne'] using this
  have h4 := is_const_of_deriv_eq_zero (H.smooth.differentiable (by simp)) h3 1 2
  rw [H.one 1 (by norm_num), H.right 2 le_rfl] at h4
  norm_num at h4

/-- Restricting to [0,∞) does not change the bias. -/
theorem bias_restrict (hΩ : Ω ∈ lineDomains) {F : ℝ → ℝ} (h0 : ∀ x ∉ Ω, ∀ y ≤ 0, F y = c) {h a : ℝ}
    (H : Fits Ω h a) : bias (Ω.indicator F) h a = bias F h a := by
  rcases hΩ with rfl | rfl
  · rw [indicator_univ]
  obtain ⟨hh, h1 | rfl⟩ := H
  · have : (-1:ℝ) ∈ Ici (0:ℝ) := h1 ▸ mem_univ _
    norm_num at this
  have hc := h0 (-1) (by simp)
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
  have hb := mem_bin hh 0 x
  simp only [cell, zero_add, mem_Ioc] at hb
  congr 1
  rcases le_or_gt 0 (bin h 0 x) with hj | hj
  · have h2 : 0 ≤ (bin h 0 x : ℝ) * h := mul_nonneg (by exact_mod_cast hj) hh.le
    have hm : mass (indicator (Ici 0) F) h 0 (bin h 0 x) = mass F h 0 (bin h 0 x) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      simp only [cell, zero_add, mem_Ioc] at hy
      exact indicator_of_mem (show y ∈ Ici (0:ℝ) from h2.trans hy.1.le) F
    rw [avg, avg, hm, indicator_of_mem (show x ∈ Ici (0:ℝ) from h2.trans hb.1.le)]
  · have h2 : ((bin h 0 x : ℝ) + 1) * h ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hj) hh.le
    have hx0 : x < 0 := lt_of_le_of_ne (hb.2.trans h2) hx
    have hm1 : mass (indicator (Ici 0) F) h 0 (bin h 0 x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (Measure.ae_ne volume (0:ℝ))] with y hy hy0
      simp only [cell, zero_add, mem_Ioc] at hy
      exact indicator_of_notMem (not_le.mpr (lt_of_le_of_ne (hy.2.trans h2) hy0)) F
    have hd : dev F h 0 x = 0 := dev_const (c := c) hh fun y hy => hc y (by
      simp only [cell, zero_add, mem_Ioc] at hy; exact hy.2.trans h2)
    rw [avg, hm1, indicator_of_notMem (not_le.mpr hx0)]
    rw [dev] at hd
    rw [hd]; simp

/-- **The density.** -/
theorem exists_density (hΩ : Ω ∈ lineDomains) : ∃ f f' F : ℝ → ℝ, LineH1 Ω f f' ∧ HasCompactSupport f ∧
    0 < f 0 ∧ (∀ h a, Fits Ω h a → bias f h a = bias F h a) ∧ Swings F f' Low ∧ Swings F f' High := by
  obtain ⟨u, U⟩ := exists_shape hΩ
  have mΩ : MeasurableSet Ω := LineH1.meas_dom hΩ
  have h01 : Ioc (0:ℝ) 1 ⊆ Ω := by
    rcases hΩ with rfl | rfl
    · exact subset_univ _
    · exact fun x hx => hx.1.le
  have hz : (0:ℝ) ∈ Ω := by rcases hΩ with rfl | rfl <;> simp
  have csupp {v : ℝ → ℝ} (h : ∀ x, 2 < |x| → v x = 0) : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2)) fun x hx => by
      by_contra hk
      exact hx (h x (by by_contra h2; exact hk (abs_le.mp (not_lt.mp h2))))
  have usupp (x : ℝ) (hx : 2 < |x|) : Ω.indicator u x = 0 := by
    by_cases h : x ∈ Ω
    · rw [indicator_of_mem h, U.supp x h hx]
    · exact indicator_of_notMem h u
  have iu : Integrable (Ω.indicator u) := by
    have : IntegrableOn (Ω.indicator u) (Icc (-2) 2) :=
      (U.smooth.continuous.integrableOn_Icc).indicator mΩ
    refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp this
    by_contra hk
    exact hx (usupp x (by by_contra h2; exact hk (abs_le.mp (not_lt.mp h2))))
  have hI : 0 < ∫ x, Ω.indicator u x := by
    have : ∫ x, (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) x ≤ ∫ x, Ω.indicator u x := by
      refine integral_mono ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc) iu
        fun x => ?_
      by_cases hx : x ∈ Ioc (0:ℝ) 1
      · rw [indicator_of_mem hx, indicator_of_mem (h01 hx), U.one x ⟨by linarith [hx.1], hx.2⟩]
      · rw [indicator_of_notMem hx]; exact indicator_nonneg (fun x _ => U.nonneg x) x
    rw [integral_indicator measurableSet_Ioc, setIntegral_const] at this
    refine lt_of_lt_of_le ?_ this
    simp
  set c := 1 / ∫ x, Ω.indicator u x with hc
  have c0 : 0 < c := by positivity
  obtain ⟨F, F', a1, a2, a3, a4, a5, a6, -, a7, a8⟩ := exists_limit (U.base c0)
    (τ := min (c / 4) (1 / 4)) (by positivity) (min_le_right _ _)
  have b1 (x : ℝ) : |F x - c * u x| ≤ c / 2 := (a2 x).trans (by linarith [min_le_left (c / 4) (1 / 4)])
  have Fpos (x : ℝ) : 0 ≤ F x := by
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · have := (abs_le.mp (b1 x)).1
      rw [U.one x ⟨by linarith [hx.1], hx.2⟩] at this; linarith
    · rw [(a1 x hx).1]; exact mul_nonneg c0.le (U.nonneg x)
  have Fbd (x : ℝ) : F x ≤ |F x - c * u x| + c * u x := by linarith [le_abs_self (F x - c * u x)]
  have Fc : Continuous F := by
    have : F = fun y => F 0 + ∫ t in (0:ℝ)..y, F' t := by ext y; rw [← a6 0 y]; ring
    rw [this]
    exact continuous_const.add (intervalIntegral.continuous_primitive (fun x y =>
      ((a5.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0)
  have fz (x : ℝ) (hx : 2 < |x|) : Ω.indicator F x = 0 := by
    by_cases h : x ∈ Ω
    · rw [indicator_of_mem h, (a1 x fun k => ?_).1, U.supp x h hx, mul_zero]
      rw [abs_of_pos k.1] at hx; linarith [k.2]
    · exact indicator_of_notMem h F
  have fe : Ω.indicator F = fun x => c * Ω.indicator u x + (F x - c * u x) := by
    ext x
    by_cases h : x ∈ Ω
    · rw [indicator_of_mem h, indicator_of_mem h]; ring
    · rw [indicator_of_notMem h, indicator_of_notMem h, (a1 x fun k => h (h01 k)).1]; ring
  have fi : Integrable (Ω.indicator F) := by rw [fe]; exact (iu.const_mul c).add a3
  have hm : MemLp (Ω.indicator F) 2 volume := by
    have h1 : MemLp ((Icc (-2:ℝ) 2).indicator F) 2 volume := by
      refine (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr ?_
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn Fc.continuousOn
      have : IsFiniteMeasure (volume.restrict (Icc (-2:ℝ) 2)) := ⟨by simp⟩
      exact .of_bound Fc.aestronglyMeasurable M ((ae_restrict_mem measurableSet_Icc).mono hM)
    have h2 : Ω.indicator F = Ω.indicator ((Icc (-2:ℝ) 2).indicator F) := by
      ext x
      by_cases hx : x ∈ Icc (-2:ℝ) 2
      · by_cases h : x ∈ Ω
        · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem hx]
        · rw [indicator_of_notMem h, indicator_of_notMem h]
      · rw [fz x (by by_contra h2; exact hx (abs_le.mp (not_lt.mp h2))), eq_comm]
        by_cases h : x ∈ Ω
        · rw [indicator_of_mem h, indicator_of_notMem hx]
        · rw [indicator_of_notMem h]
    rw [h2]; exact h1.indicator mΩ.nullMeasurableSet
  have out (x : ℝ) (hx : x ∉ Ω) (y : ℝ) (hy : y ≤ 0) : F y = c := by
    rw [(a1 y fun k => absurd k.1 (not_lt.mpr hy)).1, (U.out x hx).2 y hy, mul_one]
  refine ⟨Ω.indicator F, F', F, ⟨fun x hx => ⟨indicator_of_notMem hx F, ?_⟩, fun x =>
    indicator_nonneg (fun x _ => Fpos x) x, fi, ?_, hm, a5, fun x hx y hy => ?_⟩, csupp fz, ?_,
    fun h a H => bias_restrict hΩ out H, a7, a8⟩
  · obtain ⟨k1, k2⟩ := U.out x hx
    have hd : deriv u x = 0 := by
      have : u =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [Iic_mem_nhds k1] with y hy using k2 y hy
      rw [this.deriv_eq]; simp
    rw [(a1 x fun k => absurd k.1 (not_lt.mpr k1.le)).2, hd, mul_zero]
  · rw [fe, integral_add (iu.const_mul c) a3, a4, integral_const_mul, hc, add_zero]
    field_simp
  · rw [indicator_of_mem hx, indicator_of_mem hy, a6]
  · rw [indicator_of_mem hz, (a1 0 (by simp)).1, U.one 0 (by norm_num), mul_one]; exact c0

end OracleCount.RegularSecond.LineValues
