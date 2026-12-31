module

public import EdgePlaces.EndsUpper
import Mathlib.Tactic

/-! # Long budgets for a general curve: the limit

`ends_limit`: let ψ come down to C like c r^(-p). Then ν^p times the least excess of
∫ θ f ψ(ν ρ/θ) over C ∫ θ f tends to c I_p^(1+p), for every density f in H¹[0,1] with I_p finite.
`ends_slow`: if I_p = ∞ it tends to ∞. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot GridGeneral ScoreWeight
variable {f : ℝ → ℝ} {ψ : ℝ → ℝ≥0∞} {c C p y : ℝ}

/-- The loss with free edges, C ∫ θ f. -/
def freeLoss (f : ℝ → ℝ) (C : ℝ) : ℝ := C * ∫ x, theta f x * f x ∂unitVol

theorem freeLoss_nonneg (h : H1Density f) (hC : 0 ≤ C) : 0 ≤ freeLoss f C :=
  mul_nonneg hC (integral_nonneg_of_ae (free_nonneg h))

/-- The part of I_p where f is small vanishes. -/
theorem small_part (h : H1Density f) (hI : edgeInt f p ≠ ⊤) (R : ℝ) :
    Tendsto (fun q : ℝ => ∫ x, ({x | q * (f x)^(1/(1+p)) < R}).indicator (edgeW f p) x ∂unitVol)
      atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := unitVol)]
  refine tendsto_integral_filter_of_dominated_convergence (edgeW f p) ?_ ?_ (edgeW_int h hI) ?_
  · refine Eventually.of_forall fun q => ?_
    exact (edgeW_int h hI).aestronglyMeasurable.indicator₀
      (nullMeasurableSet_lt (((h1_aemeas h).snd.pow_const _).const_mul q) aemeasurable_const)
  · refine Eventually.of_forall fun q => (edgeW_nonneg h p).mono fun x hx => ?_
    refine (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg hx)
  · filter_upwards [h1_ae h, edgeW_eq h p] with x h1 h2
    rcases h1.1.eq_or_lt with h3 | h3
    · have : edgeW f p x = 0 := by rw [h2, theta_zero h3.symm, zero_mul]
      simp [indicator, this]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_id.atTop_mul_const (show 0 < (f x)^(1/(1+p)) by positivity)
        ).eventually_ge_atTop R] with q hq
      rw [indicator_of_notMem (by simpa using hq)]

/-- **Upper bound.** For p < 2 the density ρ is bounded below by a positive number. -/
theorem ends_upper (E : EndLaw ψ C c p) (h : H1Density f) (hI : edgeInt f p ≠ ⊤)
    (h0 : 0 < (edgeInt f p).toReal) (hy : c * (edgeInt f p).toReal^(1+p) < y) :
    ∀ᶠ ν : ℝ in atTop, ∃ ρ, Alloc ρ ∧ (p < 2 → ∃ a > 0, Placement ρ a) ∧
      curveLoss f ψ (fun x => ν * ρ x / theta f x) ≤
        ENNReal.ofReal (freeLoss f C + y * ν^(-p)) := by
  have hp := E.power
  set I := (edgeInt f p).toReal
  obtain ⟨κ, h1, h2⟩ := exists_between ((lt_div_iff₀ (by positivity)).2 hy)
  rw [lt_div_iff₀ (by positivity)] at h2
  have hκ : 0 ≤ κ := (E.pos.trans h1).le
  obtain ⟨R, B, hR, hB, hψ⟩ := E.up h1
  have eI : I^p * I = I^(1+p) := by rw [add_comm, Real.rpow_add_one h0.ne']
  have hA := edge_alloc h hI h0
  rcases lt_or_ge p 2 with hp2 | hp2
  · rw [max_eq_right hp2.le] at hψ
    set D := ∫ x, |deriv f x|^2 ∂unitVol
    set u : ℝ := (2-p)/4
    have hu : 0 < u := by unfold u; linarith
    have hd : Tendsto (fun ν : ℝ => ν^(-u)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hu
    have hlim : Tendsto (fun ν : ℝ => κ * ((1-ν^(-u))^(-p) * (I^p * I)) + B * ν^(-(2*u)) * D) atTop
        (𝓝 (κ * ((1-0)^(-p) * (I^p * I)) + B * 0 * D)) := by
      refine (Tendsto.const_mul κ (Tendsto.mul_const _ ?_)).add
        (((tendsto_rpow_neg_atTop (by positivity)).const_mul B).mul_const D)
      exact (hd.const_sub 1).rpow_const (.inl (by norm_num))
    rw [sub_zero, Real.one_rpow, one_mul, mul_zero, zero_mul, add_zero, eI] at hlim
    filter_upwards [hlim.eventually_lt_const h2, eventually_gt_atTop 1] with ν h3 hν1
    have hν : 0 < ν := one_pos.trans hν1
    have hδ : 0 < ν^(-u) := by positivity
    have hδ1 : ν^(-u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hν1 (neg_lt_zero.2 hu)
    have hP := hA.mix hδ1.le
    refine ⟨_, hP.alloc hδ.le, fun _ => ⟨_, hδ, hP⟩,
      (mix_le h E.base hp hκ hB hψ hI h0 hν hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have e1 : ((1-ν^(-u)) * (ν/I))^(-p) = (1-ν^(-u))^(-p) * I^p * ν^(-p) := by
      rw [Real.mul_rpow (sub_nonneg.2 hδ1.le) (by positivity), Real.div_rpow hν.le h0.le,
        Real.rpow_neg h0.le, div_inv_eq_mul]; ring
    have e2 : (ν * ν^(-u))^(-2:ℝ) = ν^(-(2*u)) * ν^(-p) := by
      rw [Real.mul_rpow hν.le hδ.le, ← Real.rpow_mul hν.le, ← Real.rpow_add hν,
        ← Real.rpow_add hν]
      congr 1; unfold u; ring
    rw [e1, e2]
    rw [← eI] at h3
    change C * _ + κ * _ * I + B * _ * D ≤ _
    unfold freeLoss
    linarith [mul_le_mul_of_nonneg_right h3.le (show 0 ≤ ν^(-p) by positivity)]
  · rw [max_eq_left hp2] at hψ
    have hlim : Tendsto (fun ν : ℝ => I^p * (κ * I + B * ∫ x,
        ({x | ν/I * (f x)^(1/(1+p)) < R}).indicator (edgeW f p) x ∂unitVol)) atTop
        (𝓝 (I^p * (κ * I + B * 0))) :=
      ((((small_part h hI R).comp (tendsto_id.atTop_div_const h0)).const_mul B).const_add
        _).const_mul _
    rw [mul_zero, add_zero, show I^p * (κ * I) = κ * (I^p * I) by ring, eI] at hlim
    filter_upwards [hlim.eventually_lt_const h2, eventually_gt_atTop 0] with ν h3 hν
    refine ⟨_, hA, fun h4 => absurd h4 hp2.not_gt,
      (pure_le h E.base hp hκ hB hψ hI h0 hν).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have e1 : (ν/I)^(-p) = I^p * ν^(-p) := by
      rw [Real.div_rpow hν.le h0.le, Real.rpow_neg h0.le, div_inv_eq_mul, mul_comm]
    rw [e1]
    unfold freeLoss
    linarith [mul_le_mul_of_nonneg_right h3.le (show 0 ≤ ν^(-p) by positivity)]

/-- If I_p = 0 there is nothing to lose. -/
theorem least_flat (h : H1Density f) (h0 : edgeInt f p = 0) (ν : ℝ) :
    leastLoss f ψ ν = 0 ∧ freeLoss f C = 0 := by
  have h1 : ∀ᵐ x ∂unitVol, theta f x * f x = 0 := by
    rw [edgeInt, lintegral_eq_zero_iff' (edgeW_meas h p).ennreal_ofReal] at h0
    filter_upwards [h0, edgeW_eq h p, h1_ae h, theta_nonneg h] with x h1 h2 h3 h4
    rcases h3.1.eq_or_lt with h5 | h5
    · rw [← h5, mul_zero]
    · have h6 : edgeW f p x ≤ 0 := ENNReal.ofReal_eq_zero.1 h1
      rw [h2] at h6
      have : theta f x ≤ 0 := nonpos_of_mul_nonpos_left h6 (by positivity)
      rw [le_antisymm this h4, zero_mul]
  constructor
  · refine le_antisymm ((iInf_le _ ⟨_, unit_alloc⟩).trans_eq ?_) zero_le
    rw [curveLoss, lintegral_congr_ae (g := fun _ => 0) (h1.mono fun x hx => by simp [hx]),
      lintegral_zero]
  · rw [freeLoss, integral_eq_zero_of_ae h1, mul_zero]

/-- **Few edges, one computation.** Let ψ come down to C ≥ 0 like c r^(-p), with c, p > 0, stay away
from C on bounded ranges of r, and be at most C + A(r^(-p) + r^(-2)). Let f be a density in H¹[0,1]
with I_p < ∞. Then ν^p times the least excess of ∫ θ f ψ(ν ρ/θ) over C ∫ θ f tends to
c I_p^(1+p). -/
theorem ends_limit (E : EndLaw ψ C c p) (h : H1Density f) (hI : edgeInt f p ≠ ⊤) :
    Tendsto (fun ν : ℝ => ν^p * ((leastLoss f ψ ν).toReal - freeLoss f C)) atTop
      (𝓝 (c * (edgeInt f p).toReal^(1+p))) := by
  have hp := E.power
  rcases eq_or_ne (edgeInt f p) 0 with h0 | h0
  · simp only [(least_flat (ψ := ψ) (C := C) h h0 _).1, (least_flat (ψ := ψ) (C := C) h h0 0).2, h0]
    simp [Real.zero_rpow (show 1+p ≠ 0 by positivity)]
  have h0 := ENNReal.toReal_pos h0 hI
  have hJ := freeLoss_nonneg h E.base
  have key {ν z : ℝ} (hν : 0 < ν) : ν^p * (freeLoss f C + z * ν^(-p) - freeLoss f C) = z := by
    rw [add_sub_cancel_left, mul_left_comm, ← Real.rpow_add hν, add_neg_cancel, Real.rpow_zero,
      mul_one]
  have hfin : ∀ᶠ ν : ℝ in atTop, leastLoss f ψ ν ≠ ⊤ := by
    filter_upwards [ends_upper E h hI h0 (lt_add_one _)] with ν ⟨ρ, hρ, _, h1⟩
    exact ((iInf_le _ ⟨ρ, hρ⟩).trans_lt (h1.trans_lt ENNReal.ofReal_lt_top)).ne
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hc1 : Tendsto (fun z : ℝ => z * c * (z * (edgeInt f p).toReal)^(1+p)) (𝓝[<] 1)
        (𝓝 (1 * c * (1 * (edgeInt f p).toReal)^(1+p))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (tendsto_id.mul_const c).mul
        ((tendsto_id.mul_const _).rpow_const (.inr (by positivity)))
    rw [one_mul, one_mul] at hc1
    obtain ⟨z, h1, h2, h3⟩ := ((hc1.eventually_const_lt hy).and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    filter_upwards [ends_lower E h (κ := z*c) (N := z * (edgeInt f p).toReal)
      (mul_nonneg h2.le E.pos.le) (mul_lt_of_lt_one_left E.pos h3) (mul_pos h2 h0)
      ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hI).2 (mul_lt_of_lt_one_left h0 h3)),
      eventually_gt_atTop 0, hfin] with ν h4 hν h5
    have h6 := (ENNReal.ofReal_le_iff_le_toReal h5).1 h4
    refine h1.trans_le ((key hν).symm.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact sub_le_sub_right h6 _
  · obtain ⟨z, h1, h2⟩ := exists_between hy
    have hz : 0 ≤ z := le_trans (mul_nonneg E.pos.le (by positivity)) h1.le
    filter_upwards [ends_upper E h hI h0 h1, eventually_gt_atTop 0] with ν ⟨ρ, hρ, _, h3⟩ hν
    have h5 : leastLoss f ψ ν ≤ ENNReal.ofReal (freeLoss f C + z * ν^(-p)) :=
      (iInf_le _ ⟨ρ, hρ⟩).trans h3
    have h4 := ENNReal.toReal_le_of_le_ofReal (by positivity) h5
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (key hν)) h2
    exact sub_le_sub_right h4 _

/-- **If I_p = ∞ the excess is of larger order than ν^(-p).** -/
theorem ends_slow (E : EndLaw ψ C c p) (h : H1Density f) (hI : edgeInt f p = ⊤) (M : ℝ) :
    ∀ᶠ ν : ℝ in atTop, ENNReal.ofReal (freeLoss f C + M * ν^(-p)) ≤ leastLoss f ψ ν := by
  have hp := E.power
  have hc := E.pos
  have h1 : Tendsto (fun N : ℝ => c/2 * N^(1+p)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).const_mul_atTop (by positivity)
  obtain ⟨N, h2, hN⟩ := ((h1.eventually_ge_atTop M).and (eventually_gt_atTop 0)).exists
  filter_upwards [ends_lower E h (κ := c/2) (N := N) (by positivity) (half_lt_self hc) hN
    (hI ▸ ENNReal.ofReal_lt_top), eventually_gt_atTop 0] with ν h3 hν
  refine (ENNReal.ofReal_le_ofReal ?_).trans h3
  unfold freeLoss
  gcongr

end OracleCount.EdgePlaces
