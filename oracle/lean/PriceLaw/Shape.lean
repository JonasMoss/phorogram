module

public import PriceLaw.Gain
import Mathlib.Tactic

/-! # Where the bins are, for many bins

A histogram with about l n^{1/3} bins and nearly the least loss has bins with density
`binDens f t` n^{1/3}, where t is a maximizer of G*(t) - l t (`bins_place`, `bins_place_all`).
Under `PriceLaw c` and with Q finite, `binDens f t` / l tends to |f'|^{2/3} f^{-1/6} / Q in L¹ as
l → ∞ (`few_shape`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open GeneralPilot SharpRisk Budget Tolerance

variable {f : ℝ → ℝ} {c l t s ε : ℝ}

/-- `binDens` with the right derivative of P, which exists at every point. -/
def rightDens (f : ℝ → ℝ) (t x : ℝ) : ℝ := (deriv f x ^ 2 / f x)^(1/3:ℝ) * rightP (t / f x)

/-- For each price the two densities agree almost everywhere, since f' = 0 almost everywhere on the
levels that belong to corners of P. -/
theorem binDens_right (h : H1Density f) (ht : 0 < t) :
    ∀ᵐ x ∂unitVol, rightDens f t x = binDens f t x := by
  let S : Set ℝ := {x ∈ Ioi (0:ℝ) | ¬ DifferentiableAt ℝ priceP x}
  have hS : ((fun s => t/s) '' S).Countable := (concave_corners priceP_concave).image _
  filter_upwards [GridGeneral.level_slope h.dens hS, GridGeneral.ext_ae f, ScoreWeight.h1_ae h]
    with x h1 h2 h3
  rw [h2.1, h2.2] at h1
  rcases h3.1.eq_or_lt with h4 | h4
  · rw [rightDens, binDens, ← h4, div_zero, Real.zero_rpow (by norm_num), zero_mul, zero_mul]
  by_cases h5 : DifferentiableAt ℝ priceP (t / f x)
  · rw [rightDens, binDens, rightP_eq h5]
  · rw [rightDens, binDens, h1 ⟨t / f x, ⟨div_pos ht h4, h5⟩, by field_simp⟩,
      zero_pow two_ne_zero, zero_div, Real.zero_rpow (by norm_num), zero_mul, zero_mul]

/-- The density at x, scaled by t^{1/6}. -/
theorem rightDens_scaled {x : ℝ} (hx : 0 ≤ f x) (ht : 0 < t) : t^(1/6:ℝ) * rightDens f t x =
    qDens f x * ((t / f x)^(1/6:ℝ) * rightP (t / f x)) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [rightDens, qDens, ← h0, div_zero, Real.zero_rpow (by norm_num),
      Real.zero_rpow (by norm_num)]
    ring
  have h1 : (deriv f x ^ 2)^(1/3:ℝ) = |deriv f x|^(2/3:ℝ) := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
  rw [rightDens, qDens, Real.div_rpow (sq_nonneg _) h0.le, h1, Real.div_rpow ht.le h0.le,
    show (-(1/6):ℝ) = 1/6 - 1/3 by norm_num, Real.rpow_sub h0]
  have : 0 < f x ^ (1/6:ℝ) := by positivity
  field_simp

/-- The slopes of P are at most a multiple of s^{-1/6}, for all s. -/
theorem rightP_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, 0 < s →
    0 ≤ s^(1/6:ℝ) * rightP s ∧ s^(1/6:ℝ) * rightP s ≤ K := by
  obtain ⟨-, K, -, -, hK⟩ := priceP_order
  have h1 (s : ℝ) (hs : 0 < s) : 0 ≤ s^(1/6:ℝ) * rightP s ∧ s^(1/6:ℝ) * rightP s ≤ K := by
    have h2 := rightP_above hs
    have h3 := h2 (s+1) (by linarith)
    have h4 := priceP_mono (mem_Ici.2 hs.le) (mem_Ici.2 (by linarith : 0 ≤ s+1)) (by linarith)
    have h5 := h2 0 le_rfl
    rw [priceP_zero] at h5
    refine ⟨mul_nonneg (by positivity) (by linarith), ?_⟩
    have h6 : s^(1/6:ℝ) = s^(-(5/6):ℝ) * s := by
      nth_rw 3 [← Real.rpow_one s]
      rw [← Real.rpow_add hs]; norm_num
    rw [h6, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (show s * rightP s ≤ K * s^(5/6:ℝ) by linarith [hK s hs])
      (by positivity)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, mul_one]
  exact ⟨K, (h1 1 one_pos).1.trans (h1 1 one_pos).2, h1⟩

theorem binDens_meas (h : H1Density f) (t : ℝ) : AEStronglyMeasurable (binDens f t) unitVol := by
  have h1 : AEMeasurable f unitVol := dens_ae h
  exact ((((measurable_deriv f).aemeasurable.pow_const 2).div h1).pow_const _ |>.mul
    ((measurable_deriv priceP).comp_aemeasurable (h1.const_div t))).aestronglyMeasurable

theorem rightDens_meas (h : H1Density f) (ht : 0 < t) :
    AEStronglyMeasurable (rightDens f t) unitVol :=
  (binDens_meas h t).congr ((binDens_right h ht).mono fun _ hx => hx.symm)

theorem qDens_unit (h : H1Density f) (hQ : budgetQ f ≠ ⊤) : Integrable (qDens f) unitVol :=
  ((budgetQ_finite h).1 hQ).1

/-- The density of the bins is integrable if Q is finite. -/
theorem binDens_integrable (h : H1Density f) (hQ : budgetQ f ≠ ⊤) (ht : 0 < t) :
    Integrable (binDens f t) unitVol := by
  obtain ⟨K, hK, hb⟩ := rightP_bound
  refine ((qDens_unit h hQ).mul_const (K / t^(1/6:ℝ))).mono' (binDens_meas h t) ?_
  filter_upwards [binDens_right h ht, ScoreWeight.h1_ae h] with x h1 h2
  have ht6 : 0 < t^(1/6:ℝ) := by positivity
  have hq := qDens_nonneg h2.1
  have h3 := rightDens_scaled h2.1 ht
  rw [← h1, ← mul_div_assoc, le_div_iff₀ ht6, Real.norm_eq_abs, ← abs_of_pos ht6, ← abs_mul,
    mul_comm, h3]
  rcases h2.1.eq_or_lt with h4 | h4
  · have : qDens f x = 0 := by rw [qDens, ← h4, Real.zero_rpow (by norm_num), mul_zero]
    simp [this]
  · obtain ⟨h5, h6⟩ := hb _ (div_pos ht h4)
    rw [abs_of_nonneg (mul_nonneg hq h5)]
    exact mul_le_mul_of_nonneg_left h6 hq

/-- **The density of the bins for a small price t** is about (5/6) c t^{-1/6} |f'|^{2/3} f^{-1/6},
in L¹. -/
theorem binDens_law (hP : PriceLaw c) (h : H1Density f) (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun t : ℝ => ∫ x, |t^(1/6:ℝ) * binDens f t x - 5/6*c * qDens f x| ∂unitVol) (𝓝[>] 0)
      (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := rightP_bound
  have hc := hP.pos
  have hq := qDens_unit h hQ
  have h1 : Tendsto (fun t : ℝ => ∫ x, |t^(1/6:ℝ) * rightDens f t x - 5/6*c * qDens f x| ∂unitVol)
      (𝓝[>] 0) (𝓝 (∫ _, (0:ℝ) ∂unitVol)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => qDens f x * (K + 5/6*c))
      ?_ ?_ (hq.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (((rightDens_meas h ht).const_mul _).sub
        (hq.aestronglyMeasurable.const_mul _)).norm
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ScoreWeight.h1_ae h] with x hx
      have hq0 := qDens_nonneg hx.1
      rw [Real.norm_eq_abs, abs_abs, rightDens_scaled hx.1 ht, mul_comm (5/6*c), ← mul_sub, abs_mul,
        abs_of_nonneg hq0]
      rcases hx.1.eq_or_lt with h4 | h4
      · have : qDens f x = 0 := by rw [qDens, ← h4, Real.zero_rpow (by norm_num), mul_zero]
        simp [this]
      · obtain ⟨h5, h6⟩ := hb _ (div_pos (mem_Ioi.1 ht) h4)
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hq0
    · filter_upwards [ScoreWeight.h1_ae h] with x hx
      have h3 : Tendsto (fun t : ℝ => |qDens f x * ((t / f x)^(1/6:ℝ) * rightP (t / f x)) -
          5/6*c * qDens f x|) (𝓝[>] 0) (𝓝 0) := by
        rcases hx.1.eq_or_lt with h0 | h0
        · have h4 : qDens f x = 0 := by rw [qDens, ← h0, Real.zero_rpow (by norm_num), mul_zero]
          simp [h4]
        · have h4 := ((((rightP_law hP).comp (div_right_tendsto h0)).const_mul
            (qDens f x)).sub_const (5/6*c * qDens f x)).abs
          rw [show qDens f x * (5/6*c) - 5/6*c * qDens f x = 0 by ring, abs_zero] at h4
          exact h4
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [rightDens_scaled hx.1 ht]
  rw [integral_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact integral_congr_ae ((binDens_right h ht).mono fun x hx => by simp only [hx])

/-- All maximizers of G*(t) - l t are small for large l. -/
theorem max_small (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hQ : budgetQ f ≠ ⊤)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ l : ℝ in atTop, 0 < l ∧ ∀ t, 0 ≤ t →
      (∀ s, 0 ≤ s → priceG f s - l*s ≤ priceG f t - l*t) → 0 < t ∧ t ≤ r := by
  obtain ⟨K, -, hb⟩ := gain_bound
  filter_upwards [eventually_ge_atTop ((K * (budgetQ f).toReal + 1) / r^(1/6:ℝ)),
    eventually_gt_atTop 0] with l h1 hl
  refine ⟨hl, fun t ht hm => ?_⟩
  have ht0 := max_pos h hne hl ht hm
  refine ⟨ht0, not_lt.1 fun h2 => ?_⟩
  have h3 := large_price hl hr h2.le h1
  have h4 := hb f h hQ t ht
  have h5 := hm 0 le_rfl
  have h6 : 0 < t^(5/6:ℝ) := by positivity
  linarith

/-- **The places of the bins, the exact limit**, for all maximizers t at once. -/
theorem few_shape_all (hP : PriceLaw c) (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : budgetQ f ≠ ⊤) (hε : 0 < ε) : ∀ᶠ l : ℝ in atTop, ∀ t, 0 ≤ t →
      (∀ s, 0 ≤ s → priceG f s - l*s ≤ priceG f t - l*t) →
      IntervalIntegrable (binDens f t) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, |binDens f t x / l - qDens f x / (budgetQ f).toReal| ≤ ε := by
  have hq := q_pos h hne hQ
  have hqi := qDens_unit h hQ
  have hqI : ∫ x, qDens f x ∂unitVol = (budgetQ f).toReal := by
    rw [budgetQ_integral h, intervalIntegral.integral_of_le zero_le_one]; rfl
  set q := (budgetQ f).toReal
  have hc := hP.pos
  have ha : 0 < c * q := mul_pos hc hq
  obtain ⟨e, he, he1, he2⟩ : ∃ e, 0 < e ∧ e ≤ 5*(c*q)/12 ∧ e ≤ 5*(c*q)*ε/24 :=
    ⟨min (5*(c*q)/12) (5*(c*q)*ε/24), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨r, hr, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((above_law (gain_law hP h hQ) he).and ((binDens_law hP h hQ).eventually_le_const he))
  filter_upwards [max_small h hne hQ hr] with l ⟨hl, h2⟩ t ht hm
  obtain ⟨ht0, htr⟩ := h2 t ht hm
  obtain ⟨h3, h4⟩ := h1 ⟨ht0, htr⟩
  have h5 := abs_le.1 (h3 l fun s hs => by linarith [hm s hs])
  have hB := binDens_integrable h hQ ht0
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hB, ?_⟩
  set m := t^(1/6:ℝ)
  have hm0 : 0 < m := by positivity
  have hy : 0 < m*l := mul_pos hm0 hl
  have hD : Integrable (fun x => |m * binDens f t x - 5/6*c * qDens f x|) unitVol :=
    ((hB.const_mul m).sub (hqi.const_mul (5/6*c))).abs
  have h6 : ∫ x, |binDens f t x / l - qDens f x / q| ∂unitVol ≤
      ∫ x, (|m * binDens f t x - 5/6*c * qDens f x| / (m*l) +
        qDens f x * (|5/6*(c*q) - m*l| / (m*l*q))) ∂unitVol := by
    refine integral_mono_ae ((hB.div_const l).sub (hqi.div_const q)).abs
      ((hD.div_const _).add (hqi.mul_const _)) ?_
    filter_upwards [ScoreWeight.h1_ae h] with x hx
    have e1 : binDens f t x / l - qDens f x / q = (m * binDens f t x - 5/6*c * qDens f x) / (m*l) +
        qDens f x * ((5/6*(c*q) - m*l) / (m*l*q)) := by field_simp; ring
    simp only [e1]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_div, abs_of_pos hy, abs_mul (qDens f x), abs_of_nonneg (qDens_nonneg hx.1), abs_div,
      abs_of_pos (mul_pos hy hq)]
  rw [integral_add (hD.div_const _) (hqi.mul_const _), integral_div, integral_mul_const, hqI] at h6
  have h7 : |5/6*(c*q) - m*l| ≤ e := abs_le.2 ⟨by linarith [h5.2], by linarith [h5.1]⟩
  have h8 : q * (|5/6*(c*q) - m*l| / (m*l*q)) = |5/6*(c*q) - m*l| / (m*l) := by field_simp
  rw [h8, ← add_div] at h6
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine h6.trans ((div_le_iff₀ hy).2 ?_)
  have h9 : ε * (5*(c*q)/12) ≤ ε * (m*l) := mul_le_mul_of_nonneg_left (by linarith [h5.1]) hε.le
  linarith

/-- **The places of the bins, the exact limit.** The density of the bins, divided by l, tends to
|f'|^{2/3} f^{-1/6} / Q in L¹, for every choice T(l) of a maximizer of G*(t) - l t. -/
theorem few_shape (hP : PriceLaw c) (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : budgetQ f ≠ ⊤) {T : ℝ → ℝ} (hT : ∀ l, 0 < l → 0 ≤ T l ∧
      ∀ s, 0 ≤ s → priceG f s - l*s ≤ priceG f (T l) - l*T l) :
    Tendsto (fun l : ℝ => ∫ x in (0:ℝ)..1, |binDens f (T l) x / l -
      |deriv f x|^(2/3:ℝ) * f x^(-(1/6):ℝ) / (budgetQ f).toReal|) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [few_shape_all hP h hne hQ (half_pos hε), eventually_gt_atTop 0] with l h1 hl
  have h2 := (h1 (T l) (hT l hl).1 (hT l hl).2).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => abs_nonneg _)]
  exact h2.trans_lt (half_lt_self hε)

end OracleCount.PriceLimit
