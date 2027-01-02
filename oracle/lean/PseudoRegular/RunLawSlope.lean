module

public import PseudoRegular.RunLaw
public import PriceLaw.Shape
import Mathlib.Tactic

/-! # Run-start intensities in the small-price regime

The right derivative gives a representative valid for pointwise convergence through
prices at corners of the concave curve. The ordinary derivative agrees almost
everywhere for each fixed price, which suffices for convergence in L¹.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk Budget Tolerance PriceLimit

variable {f : ℝ → ℝ} {c t s ε : ℝ}

theorem RunLaw.zero (h : RunLaw c) :
    Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (priceU s - priceU 0)) (𝓝[>] 0) (𝓝 c) := by
  rw [priceU_zero]; exact h

/-- The right derivative of U. -/
def rightU (s : ℝ) : ℝ := derivWithin priceU (Ioi s) s

theorem rightU_above (hs : 0 < s) : Above priceU s (rightU s) := by
  have h1 := (priceU_concave.neg.differentiableWithinAt_Ioi_of_mem_interior
    (by rwa [interior_Ici] : s ∈ interior (Ici (0:ℝ)))).neg
  rw [neg_neg] at h1
  exact above_right priceU_concave hs h1.hasDerivWithinAt

theorem rightU_eq (h : DifferentiableAt ℝ priceU s) : rightU s = deriv priceU s :=
  h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi s)

/-- **The slope of U near zero** is (5/6) c s^{-1/6}, for the derivative and for both one-sided
derivatives. -/
theorem RunLaw.slope (h : RunLaw c) (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p,
    HasDerivAt priceU p s ∨ HasDerivWithinAt priceU p (Ioi s) s ∨
      HasDerivWithinAt priceU p (Iio s) s → |s^(1/6:ℝ) * p - 5/6*c| ≤ ε := by
  filter_upwards [above_law h.zero hε, self_mem_nhdsWithin] with s h1 hs p hp
  refine h1 p ?_
  rcases hp with hp | hp | hp
  · exact above_right priceU_concave hs hp.hasDerivWithinAt
  · exact above_right priceU_concave hs hp
  · exact above_left priceU_concave hs hp

theorem rightU_law (h : RunLaw c) :
    Tendsto (fun s : ℝ => s^(1/6:ℝ) * rightU s) (𝓝[>] 0) (𝓝 (5/6*c)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [above_law h.zero (half_pos hε), self_mem_nhdsWithin] with s h1 hs
  rw [Real.dist_eq]
  exact (h1 _ (rightU_above hs)).trans_lt (half_lt_self hε)

/-- `startDens` with the right derivative of U, which exists at every positive price. -/
def rightStart (f : ℝ → ℝ) (t x : ℝ) : ℝ := (deriv f x ^ 2 / f x)^(1/3:ℝ) * rightU (t / f x)

/-- For each price the two densities agree almost everywhere, since f' = 0 almost everywhere on the
levels that belong to corners of U. -/
theorem startDens_right (h : H1Density f) (ht : 0 < t) :
    ∀ᵐ x ∂unitVol, rightStart f t x = startDens f t x := by
  let S : Set ℝ := {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ priceU x}
  have hS : ((fun s => t/s) '' S).Countable := (concave_corners priceU_concave).image _
  filter_upwards [GridGeneral.level_slope h.dens hS, GridGeneral.ext_ae f, ScoreWeight.h1_ae h]
    with x h1 h2 h3
  rw [h2.1, h2.2] at h1
  rcases h3.1.eq_or_lt with h4 | h4
  · rw [rightStart, startDens, ← h4, div_zero, Real.zero_rpow (by norm_num), zero_mul, zero_mul]
  by_cases h5 : DifferentiableAt ℝ priceU (t / f x)
  · rw [rightStart, startDens, rightU_eq h5]
  · rw [rightStart, startDens, h1 ⟨t / f x, ⟨div_pos ht h4, h5⟩, by field_simp⟩,
      zero_pow two_ne_zero, zero_div, Real.zero_rpow (by norm_num), zero_mul, zero_mul]

/-- The density at x, scaled by t^{1/6}. -/
theorem rightStart_scaled {x : ℝ} (hx : 0 ≤ f x) (ht : 0 < t) : t^(1/6:ℝ) * rightStart f t x =
    qDens f x * ((t / f x)^(1/6:ℝ) * rightU (t / f x)) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [rightStart, qDens, ← h0, div_zero, Real.zero_rpow (by norm_num),
      Real.zero_rpow (by norm_num)]
    ring
  have h1 : (deriv f x ^ 2)^(1/3:ℝ) = |deriv f x|^(2/3:ℝ) := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  rw [rightStart, qDens, Real.div_rpow (sq_nonneg _) h0.le, h1, Real.div_rpow ht.le h0.le,
    show (-(1/6):ℝ) = 1/6 - 1/3 by norm_num, Real.rpow_sub h0]
  have : 0 < f x ^ (1/6:ℝ) := by positivity
  field_simp

/-- The slopes of U are at most a multiple of s^{-1/6}, for all s. -/
theorem rightU_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, 0 < s →
    0 ≤ s^(1/6:ℝ) * rightU s ∧ s^(1/6:ℝ) * rightU s ≤ K := by
  obtain ⟨-, K, -, -, hK⟩ := priceU_order
  have h1 (s : ℝ) (hs : 0 < s) : 0 ≤ s^(1/6:ℝ) * rightU s ∧ s^(1/6:ℝ) * rightU s ≤ K := by
    have h2 := rightU_above hs
    have h3 := h2 (s+1) (by linarith)
    have h4 := priceU_mono (mem_Ici.2 hs.le) (mem_Ici.2 (by linarith : 0 ≤ s+1)) (by linarith)
    have h5 := h2 0 le_rfl
    rw [priceU_zero] at h5
    refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
    have h6 : s^(1/6:ℝ) = s^(-(5/6):ℝ) * s := by
      nth_rw 3 [← Real.rpow_one s]
      rw [← Real.rpow_add hs]; norm_num
    rw [h6, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (show s * rightU s ≤ K * s^(5/6:ℝ) by linarith [hK s hs])
      (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, mul_one]
  exact ⟨K, (h1 1 one_pos).1.trans (h1 1 one_pos).2, h1⟩

theorem rightStart_meas (h : H1Density f) (ht : 0 < t) :
    AEStronglyMeasurable (rightStart f t) unitVol :=
  (startDens_int h ht).aestronglyMeasurable.congr ((startDens_right h ht).mono fun _ hx => hx.symm)

/-- Small-price asymptotics of run-start intensity at any point of nonnegative density. -/
theorem RunLaw.pointwise (hU : RunLaw c) {x : ℝ} (hx : 0 ≤ f x) :
    Tendsto (fun t : ℝ => t^(1/6:ℝ) * rightStart f t x) (𝓝[>] 0) (𝓝 (5/6*c * qDens f x)) := by
  have h1 : Tendsto (fun t : ℝ => qDens f x * ((t / f x)^(1/6:ℝ) * rightU (t / f x)))
      (𝓝[>] 0) (𝓝 (5/6*c * qDens f x)) := by
    rcases hx.eq_or_lt with h0 | h0
    · have h4 : qDens f x = 0 := by rw [qDens, ← h0, Real.zero_rpow (by norm_num), mul_zero]
      simp [h4]
    · rw [mul_comm (5/6*c)]
      exact (((rightU_law hU).comp (div_right_tendsto h0)).const_mul (qDens f x))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (rightStart_scaled hx ht).symm

/-- **The intensity of run starts for a small price t** is about (5/6) c t^{-1/6} |f'|^{2/3} f^{-1/6},
in L¹. -/
theorem RunLaw.start (hU : RunLaw c) (h : H1Density f) (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun t : ℝ => ∫ x, |t^(1/6:ℝ) * startDens f t x - 5/6*c * qDens f x| ∂unitVol) (𝓝[>] 0)
      (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := rightU_bound
  have hc := hU.pos
  have hq := qDens_unit h hQ
  have h1 : Tendsto (fun t : ℝ => ∫ x, |t^(1/6:ℝ) * rightStart f t x - 5/6*c * qDens f x| ∂unitVol)
      (𝓝[>] 0) (𝓝 (∫ _, (0:ℝ) ∂unitVol)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => qDens f x * (K + 5/6*c))
      ?_ ?_ (hq.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (((rightStart_meas h ht).const_mul _).sub
        (hq.aestronglyMeasurable.const_mul _)).norm
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ScoreWeight.h1_ae h] with x hx
      have hq0 := qDens_nonneg hx.1
      rw [Real.norm_eq_abs, abs_abs, rightStart_scaled hx.1 ht, mul_comm (5/6*c), ← mul_sub, abs_mul,
        abs_of_nonneg hq0]
      rcases hx.1.eq_or_lt with h4 | h4
      · have : qDens f x = 0 := by rw [qDens, ← h4, Real.zero_rpow (by norm_num), mul_zero]
        simp [this]
      · obtain ⟨h5, h6⟩ := hb _ (div_pos (mem_Ioi.1 ht) h4)
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hq0
    · filter_upwards [ScoreWeight.h1_ae h] with x hx
      have h4 := ((hU.pointwise hx.1).sub_const (5/6*c * qDens f x)).abs
      rw [sub_self, abs_zero] at h4
      exact h4
  rw [integral_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact integral_congr_ae ((startDens_right h ht).mono fun x hx => by simp only [hx])

end OracleCount.PseudoRegular
