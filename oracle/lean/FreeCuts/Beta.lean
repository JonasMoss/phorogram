module

public import FreeCuts.Turning

/-!
# Free cuts for Beta densities

The sign of the derivative of the Beta density at `x` is the sign of `(a-1)(1-x) - (b-1)x`. This is
linear in `x`, so the density has at most one turning point, `(a-1)/(a+b-2)`.
-/

open MeasureTheory Set ProbabilityTheory
noncomputable section
@[expose] public section
namespace FreeCuts

variable {a b : ℝ} {D : Set ℝ}

theorem betaPDFReal_nonneg (ha : 0 < a) (hb : 0 < b) (x : ℝ) : 0 ≤ betaPDFReal a b x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · rw [betaPDFReal, ite_eq_right h]

/-- Beta densities are densities on [0,1]. -/
theorem isDensity_beta (ha : 0 < a) (hb : 0 < b) : IsDensity (betaPDFReal a b) := by
  have h0 := betaPDFReal_nonneg ha hb
  have h1 : ∫⁻ x, ENNReal.ofReal (betaPDFReal a b x) = 1 := lintegral_betaPDF_eq_one ha hb
  have out (x : ℝ) (hx : x ∉ Ioc (0 : ℝ) 1) : betaPDFReal a b x = 0 := by
    rw [betaPDFReal, ite_eq_right fun h => hx ⟨h.1, h.2.le⟩]
  refine ⟨measurable_betaPDFReal a b, h0, fun x hx => out x fun h => hx ⟨h.1.le, h.2⟩, ?_, ?_⟩
  · refine ⟨(measurable_betaPDFReal a b).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall h0), h1]
    exact ENNReal.one_lt_top
  · rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_eq_integral_of_forall_compl_eq_zero
      out, integral_eq_lintegral_of_nonneg_ae (.of_forall h0)
      (measurable_betaPDFReal a b).aestronglyMeasurable, h1]
    simp

/-- Logarithm of the Beta density, without the constant. -/
def betaLog (a b x : ℝ) : ℝ := Real.log x * (a - 1) + Real.log (1 - x) * (b - 1)

theorem betaPDFReal_eq_exp {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal a b x = 1 / beta a b * Real.exp (betaLog a b x) := by
  rw [betaPDFReal, ite_eq_left (show 0 < x ∧ x < 1 from hx), betaLog, Real.exp_add,
    Real.rpow_def_of_pos hx.1, Real.rpow_def_of_pos (sub_pos.2 hx.2), mul_assoc]

theorem hasDerivAt_betaLog {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (betaLog a b) (((a - 1) * (1 - x) - (b - 1) * x) / (x * (1 - x))) x := by
  have h1 : x ≠ 0 := hx.1.ne'
  have h2 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have : HasDerivAt (betaLog a b) (x⁻¹ * (a - 1) + -1 / (1 - x) * (b - 1)) x :=
    ((Real.hasDerivAt_log h1).mul_const (a - 1)).add
      ((((hasDerivAt_id x).const_sub 1).log h2).mul_const (b - 1))
  refine this.congr_deriv ?_
  field_simp
  ring

theorem continuousOn_betaLog : ContinuousOn (betaLog a b) (Ioo 0 1) := fun _ hx =>
  (hasDerivAt_betaLog hx).continuousAt.continuousWithinAt

theorem continuousOn_beta (a b : ℝ) : ContinuousOn (betaPDFReal a b) (Ioo 0 1) :=
  (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn continuousOn_betaLog)).congr
    fun _ hx => betaPDFReal_eq_exp hx

theorem strictMonoOn_beta (ha : 0 < a) (hb : 0 < b) (hD : Convex ℝ D) (hs : D ⊆ Ioo 0 1)
    (h : ∀ x ∈ interior D, 0 < (a - 1) * (1 - x) - (b - 1) * x) :
    StrictMonoOn (betaPDFReal a b) D := by
  have key : StrictMonoOn (betaLog a b) D := by
    refine strictMonoOn_of_deriv_pos hD (continuousOn_betaLog.mono hs) fun x hx => ?_
    have hx' := hs (interior_subset hx)
    rw [(hasDerivAt_betaLog hx').deriv]
    exact div_pos (h x hx) (mul_pos hx'.1 (sub_pos.2 hx'.2))
  intro x hx y hy hxy
  rw [betaPDFReal_eq_exp (hs hx), betaPDFReal_eq_exp (hs hy)]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (key hx hy hxy)) (one_div_pos.2 (beta_pos ha hb))

theorem strictAntiOn_beta (ha : 0 < a) (hb : 0 < b) (hD : Convex ℝ D) (hs : D ⊆ Ioo 0 1)
    (h : ∀ x ∈ interior D, (a - 1) * (1 - x) - (b - 1) * x < 0) :
    StrictAntiOn (betaPDFReal a b) D := by
  have key : StrictAntiOn (betaLog a b) D := by
    refine strictAntiOn_of_deriv_neg hD (continuousOn_betaLog.mono hs) fun x hx => ?_
    have hx' := hs (interior_subset hx)
    rw [(hasDerivAt_betaLog hx').deriv]
    exact div_neg_of_neg_of_pos (h x hx) (mul_pos hx'.1 (sub_pos.2 hx'.2))
  intro x hx y hy hxy
  rw [betaPDFReal_eq_exp (hs hx), betaPDFReal_eq_exp (hs hy)]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (key hx hy hxy)) (one_div_pos.2 (beta_pos ha hb))

/-- A Beta density with one parameter at most 1 and the other at least 1 is strictly monotone,
unless both are 1. -/
theorem beta_monotone (ha : 0 < a) (hb : 0 < b) (h : a ≤ 1 ∧ 1 ≤ b ∨ b ≤ 1 ∧ 1 ≤ a)
    (h1 : (a, b) ≠ (1, 1)) :
    StrictMonoOn (betaPDFReal a b) (Ioo 0 1) ∨ StrictAntiOn (betaPDFReal a b) (Ioo 0 1) := by
  have hne : a ≠ 1 ∨ b ≠ 1 := by
    by_contra! hh; exact h1 (by rw [hh.1, hh.2])
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · refine .inr (strictAntiOn_beta ha hb (convex_Ioo 0 1) le_rfl fun x hx => ?_)
    rw [interior_Ioo] at hx
    have hx' := sub_pos.2 hx.2
    rcases hne with h | h
    · have := mul_pos (sub_pos.2 (lt_of_le_of_ne h2 h)) hx'
      have := mul_nonneg (sub_nonneg.2 h3) hx.1.le
      linarith
    · have := mul_nonneg (sub_nonneg.2 h2) hx'.le
      have := mul_pos (sub_pos.2 (lt_of_le_of_ne h3 (Ne.symm h))) hx.1
      linarith
  · refine .inl (strictMonoOn_beta ha hb (convex_Ioo 0 1) le_rfl fun x hx => ?_)
    rw [interior_Ioo] at hx
    have hx' := sub_pos.2 hx.2
    rcases hne with h | h
    · have := mul_pos (sub_pos.2 (lt_of_le_of_ne h3 (Ne.symm h))) hx'
      have := mul_nonneg (sub_nonneg.2 h2) hx.1.le
      linarith
    · have := mul_nonneg (sub_nonneg.2 h3) hx'.le
      have := mul_pos (sub_pos.2 (lt_of_le_of_ne h2 h)) hx.1
      linarith

/-- A Beta density other than the uniform one turns at most at `(a-1)/(a+b-2)`. -/
theorem beta_turnsOnlyAt (ha : 0 < a) (hb : 0 < b) (h1 : (a, b) ≠ (1, 1)) :
    TurnsOnlyAt (betaPDFReal a b) {(a - 1) / (a + b - 2)} := by
  intro l r hl hr hT
  have hT := hT _ (Finset.mem_singleton_self _)
  have hs : Icc l r ⊆ Ioo 0 1 := fun x hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
  have e (x : ℝ) : (a - 1) * (1 - x) - (b - 1) * x = (a - 1) - (a + b - 2) * x := by ring
  have up := strictMonoOn_beta ha hb (convex_Icc l r) hs
  have down := strictAntiOn_beta ha hb (convex_Icc l r) hs
  simp only [interior_Icc, e] at up down
  rcases lt_trichotomy (a + b - 2) 0 with h | h | h
  · by_cases hc : (a - 1) / (a + b - 2) ≤ l
    · refine .inl (up fun x hx => ?_)
      have := (div_lt_iff_of_neg h).1 (hc.trans_lt hx.1)
      linarith
    · have hc : r ≤ (a - 1) / (a + b - 2) := not_lt.1 fun h' => hT ⟨not_le.1 hc, h'⟩
      refine .inr (down fun x hx => ?_)
      have := (lt_div_iff_of_neg h).1 (hx.2.trans_le hc)
      linarith
  · simp only [h, zero_mul, sub_zero] at up down
    have : a ≠ 1 := fun h' => h1 (by rw [h', show b = 1 by linarith])
    rcases this.lt_or_gt with h' | h'
    · exact .inr (down fun _ _ => by linarith)
    · exact .inl (up fun _ _ => by linarith)
  · by_cases hc : (a - 1) / (a + b - 2) ≤ l
    · refine .inr (down fun x hx => ?_)
      have := (div_lt_iff₀ h).1 (hc.trans_lt hx.1)
      linarith
    · have hc : r ≤ (a - 1) / (a + b - 2) := not_lt.1 fun h' => hT ⟨not_le.1 hc, h'⟩
      refine .inl (up fun x hx => ?_)
      have := (lt_div_iff₀ h).1 (hx.2.trans_le hc)
      linarith

/-- If both parameters are above 1, the density increases up to `(a-1)/(a+b-2)`, which lies in
(0,1), and then decreases. -/
theorem beta_unimodal (ha : 1 < a) (hb : 1 < b) :
    (a - 1) / (a + b - 2) ∈ Ioo (0 : ℝ) 1 ∧
      StrictMonoOn (betaPDFReal a b) (Ioc 0 ((a - 1) / (a + b - 2))) ∧
      StrictAntiOn (betaPDFReal a b) (Ico ((a - 1) / (a + b - 2)) 1) := by
  have h : 0 < a + b - 2 := by linarith
  have hc : (a - 1) / (a + b - 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) h, (div_lt_one h).2 (by linarith)⟩
  refine ⟨hc, strictMonoOn_beta (by linarith) (by linarith) (convex_Ioc _ _)
    (fun x hx => ⟨hx.1, hx.2.trans_lt hc.2⟩) fun x hx => ?_,
    strictAntiOn_beta (by linarith) (by linarith) (convex_Ico _ _)
    (fun x hx => ⟨hc.1.trans_le hx.1, hx.2⟩) fun x hx => ?_⟩
  · rw [interior_Ioc] at hx
    have := (lt_div_iff₀ h).1 hx.2
    linarith
  · rw [interior_Ico] at hx
    have := (div_lt_iff₀ h).1 hx.1
    linarith

/-- If both parameters are below 1, the density decreases up to `(a-1)/(a+b-2)`, which lies in
(0,1), and then increases. -/
theorem beta_antiunimodal (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) (hb1 : b < 1) :
    (a - 1) / (a + b - 2) ∈ Ioo (0 : ℝ) 1 ∧
      StrictAntiOn (betaPDFReal a b) (Ioc 0 ((a - 1) / (a + b - 2))) ∧
      StrictMonoOn (betaPDFReal a b) (Ico ((a - 1) / (a + b - 2)) 1) := by
  have h : a + b - 2 < 0 := by linarith
  have hc : (a - 1) / (a + b - 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos_of_neg_of_neg (by linarith) h, (div_lt_one_of_neg h).2 (by linarith)⟩
  refine ⟨hc, strictAntiOn_beta ha hb (convex_Ioc _ _)
    (fun x hx => ⟨hx.1, hx.2.trans_lt hc.2⟩) fun x hx => ?_,
    strictMonoOn_beta ha hb (convex_Ico _ _)
    (fun x hx => ⟨hc.1.trans_le hx.1, hx.2⟩) fun x hx => ?_⟩
  · rw [interior_Ioc] at hx
    have := (lt_div_iff_of_neg h).1 hx.2
    linarith
  · rw [interior_Ico] at hx
    have := (div_lt_iff_of_neg h).1 hx.1
    linarith

/-! ## The theorems -/

/-- **Monotone Beta densities have no free cuts.** Let one parameter be at most 1 and the other at
least 1, not both equal to 1. Then, for every sample size, almost surely no optimal histogram has
two adjacent occupied bins of equal height. -/
theorem beta_no_free_cut (ha : 0 < a) (hb : 0 < b) (h : a ≤ 1 ∧ 1 ≤ b ∨ b ≤ 1 ∧ 1 ≤ a)
    (h1 : (a, b) ≠ (1, 1)) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw (betaPDFReal a b) n, ∀ s, IsOptimal (betaPDFReal a b) X s →
      freeKnots n s = 0 :=
  no_free_cut_of_monotone (isDensity_beta ha hb) (beta_monotone ha hb h h1) n

/-- **Every other Beta density has at most one free cut.** This holds for all parameters except
(1,1), the uniform density, and for every sample size. -/
theorem beta_at_most_one_free_cut (ha : 0 < a) (hb : 0 < b) (h1 : (a, b) ≠ (1, 1)) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw (betaPDFReal a b) n, ∀ s, IsOptimal (betaPDFReal a b) X s →
      freeKnots n s ≤ 1 :=
  at_most_one_free_cut_per_turning_point (isDensity_beta ha hb) (continuousOn_beta a b)
    _ (beta_turnsOnlyAt ha hb h1) n

end FreeCuts
