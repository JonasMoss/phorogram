module

public import TameRisk.Infinite.Low

/-! # An infinite integral: the best bins lose the rate

`lowerInfinite`: if J = ∞ then n^(2/3) times the mean loss of the best bins tends to infinity. By `lower_low` the
lower limit is at least a fixed multiple of the integral over the points where the slope and f are at most R, less
a constant. These integrals tend to infinity with R (`low_atTop`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk SquareRisk.Lower

variable {f : ℝ → ℝ}

namespace Infinite

/-- f on (0,1], and 0 elsewhere, is a density on the line. -/
theorem cut_sDens (h : L2Dens f) : SDens (cut f) where
  meas := h.meas.indicator measurableSet_Ioc
  nonneg x := indicator_nonneg (fun x _ => h.nonneg x) x
  sq a b := by
    refine (((integrable_indicator_iff measurableSet_Ioc).mpr h.two.integrable_sq).congr
      (ae_of_all _ fun x => ?_)).intervalIntegrable
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · simp only [cut, indicator_of_mem hx]
    · simp only [cut, indicator_of_notMem hx]; norm_num
  mass := by
    refine Eq.trans ?_ h.mass
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (cut_ae f)

theorem cut_near {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : cut f =ᶠ[𝓝 x] f := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using cut_eq ⟨hy.1, hy.2.le⟩

theorem low_mono (f D : ℝ → ℝ) : Monotone (low f D) :=
  fun _ _ h _ hx => ⟨hx.1.trans h, hx.2.1.trans h, hx.2.2⟩

/-- **If the rate is not integrable, its integrals over the sets `low f D R` are unbounded.** -/
theorem low_atTop (h : SDens f) {D : ℝ → ℝ} (hD : Measurable D)
    (hi : ¬ Integrable (rateAt f D) unitVol) (M : ℝ) : ∃ R : ℕ,
    M ≤ ∫ x, (low f D R).indicator (fun x => sharpC * rateAt f D x) x ∂unitVol := by
  have : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have hm : Measurable (rateAt f D) :=
    (h.meas.mul (continuous_abs.measurable.comp hD)).pow_const _
  let F (R : ℕ) (x : ℝ) : ℝ := (low f D R).indicator (rateAt f D) x
  have hF0 (R : ℕ) (x : ℝ) : 0 ≤ F R x := indicator_nonneg (fun x _ => rateAt_nonneg h D x) x
  have hFm (R : ℕ) : Measurable (F R) := hm.indicator (low_measurable h hD R)
  have hFi (R : ℕ) : Integrable (F R) unitVol := by
    refine Integrable.of_bound (hFm R).aestronglyMeasurable (((R:ℝ)*R)^(2/3:ℝ))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hF0 R x)]
    by_cases hx : x ∈ low f D R
    · simp only [F, indicator_of_mem hx, rateAt]
      exact Real.rpow_le_rpow (mul_nonneg (h.nonneg x) (abs_nonneg _))
        (mul_le_mul hx.2.1 hx.1 (abs_nonneg _) R.cast_nonneg) (by norm_num)
    · simp only [F, indicator_of_notMem hx]; positivity
  have hsup (x : ℝ) : ⨆ R, ENNReal.ofReal (F R x) = ENNReal.ofReal (rateAt f D x) := by
    refine le_antisymm (iSup_le fun R => ENNReal.ofReal_le_ofReal
      (indicator_le_self' (fun _ _ => rateAt_nonneg h D _) x)) ?_
    rcases (h.nonneg x).eq_or_lt with h2 | h2
    · rw [rateAt, ← h2, zero_mul, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
      exact zero_le
    obtain ⟨R, hR⟩ := exists_nat_ge (max |D x| (f x))
    have h3 := max_le_iff.mp hR
    refine le_iSup_of_le R (le_of_eq ?_)
    simp only [F, indicator_of_mem (show x ∈ low f D R from ⟨h3.1, h3.2, h2⟩)]
  have htop : ⨆ R, ∫⁻ x, ENNReal.ofReal (F R x) ∂unitVol = ⊤ := by
    rw [← lintegral_iSup (fun R => (hFm R).ennreal_ofReal) fun R S hRS x =>
      ENNReal.ofReal_le_ofReal (indicator_le_indicator_of_subset
        (low_mono f D (Nat.cast_le.mpr hRS)) (rateAt_nonneg h D) x)]
    simp only [hsup]
    by_contra hne
    exact hi ((lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ (rateAt_nonneg h D))).mp hne)
  obtain ⟨R, hR⟩ := lt_iSup_iff.mp (htop ▸ ENNReal.ofReal_lt_top (r := M/sharpC))
  refine ⟨R, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (hFi R) (ae_of_all _ (hF0 R))] at hR
  have h1 := (ENNReal.ofReal_lt_ofReal_iff'.mp hR).1.le
  rw [div_le_iff₀ sharpC_pos, mul_comm, ← integral_const_mul] at h1
  refine h1.trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  by_cases hx : x ∈ low f D R
  · simp only [F, indicator_of_mem hx]
  · simp only [F, indicator_of_notMem hx, mul_zero]

end Infinite
open _root_.OracleCount.TameRisk.Infinite

/-- **If J is infinite, the best bins after the data lose the rate.** -/
theorem lowerInfinite : LowerInfinite := by
  intro f h hd hi
  have hg := cut_sDens h
  have hd' : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ (cut f) x := by
    filter_upwards [hd, ae_Ioo] with x h1 hx
    exact (cut_near hx).differentiableAt_iff.mpr h1
  have hr : rate f =ᵐ[unitVol] rateAt (cut f) (deriv (cut f)) := by
    filter_upwards [ae_Ioo] with x hx
    rw [rate, rateAt, (cut_near hx).deriv_eq, (cut_near hx).eq_of_nhds]
  refine tendsto_atTop.mpr fun M => ?_
  obtain ⟨R, hR⟩ := low_atTop hg (measurable_deriv _) (fun h1 => hi (h1.congr hr.symm)) (4*|M|+13)
  filter_upwards [lower_low hg hd' R.cast_nonneg (by norm_num : (0:ℝ) < 1/3) le_rfl one_pos]
    with n h1
  rw [cut_law, cut_loss] at h1
  change M ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n
  linarith [le_abs_self M, abs_nonneg M]

end OracleCount.TameRisk
