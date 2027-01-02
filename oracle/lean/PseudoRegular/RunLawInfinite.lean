module

public import PseudoRegular.RunLawDual
public import PseudoRegular.RunLawSlope
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Budget PriceLimit

/-- A long enough chord gives a uniform positive lower bound for scaled slopes near zero. -/
theorem rightU_lower : ∃ d : ℝ, 0 < d ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), d ≤ s^(1/6:ℝ) * rightU s := by
  obtain ⟨c,K,hc,h1,h2⟩ := priceU_order
  obtain ⟨a,ha,ha1⟩ := (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/6)).eventually
    (eventually_gt_atTop (K/c))).and (eventually_gt_atTop 1)).exists
  have ha0 : 0 < a := by linarith
  have ha2 : 0 < c*a^(5/6:ℝ)-K := by linarith [(div_lt_iff₀ hc).mp ha]
  refine ⟨(c*a^(5/6:ℝ)-K)/(a-1),div_pos ha2 (by linarith),?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds
    (Iic_mem_nhds (by positivity : 0 < 1/a))] with s hs hs1
  have hs0 : 0 < s := hs
  have h3 := h1 (a*s) (by positivity) (by linarith [(le_div_iff₀ ha0).mp (mem_Iic.mp hs1)])
  rw [Real.mul_rpow ha0.le hs0.le] at h3
  have h4 := rightU_above hs0 (a*s) (by positivity)
  rw [div_le_iff₀ (by linarith : 0 < a-1)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < s^(5/6:ℝ))
  have hh : s^(1/6:ℝ)*s^(5/6:ℝ) = s := by rw [← Real.rpow_add hs0]; norm_num
  linear_combination h3 + h4 + h2 s hs0 - rightU s * (a-1) * hh

/-- With infinite Q, the normalization of the scaled start intensity diverges.
The lower slope bound and Fatou suffice, independently of the exact price law. -/
theorem Maximizes.scale_slow {f T : ℝ → ℝ} (hm : Maximizes f T)
    (h : H1Density f) (hQ : budgetQ f = ⊤) :
    Tendsto (fun l => l * (T l)^(1/6:ℝ)) atTop atTop := by
  obtain ⟨d, hd, h1⟩ := rightU_lower
  let F := fun l x => if 0 < T l then ENNReal.ofReal ((T l)^(1/6:ℝ)*rightStart f (T l) x)
    else 0
  have hmeas (l : ℝ) : AEMeasurable (F l) unitVol := by
    unfold F
    by_cases ht : 0 < T l
    · simp only [ite_eq_left ht]
      exact ((rightStart_meas h ht).const_mul _).aemeasurable.ennreal_ofReal
    · simp only [ite_eq_right ht]; exact aemeasurable_const
  have hinf : ∞ ≤ liminf (fun l => ∫⁻ x, F l x ∂unitVol) atTop := by
    refine le_trans ?_ (lintegral_liminf_le' hmeas)
    rw [← ENNReal.mul_top (ENNReal.ofReal_pos.mpr hd).ne', ← hQ, budgetQ_eq h,
      ← lintegral_const_mul'' _ (qDens_ae h)]
    refine lintegral_mono_ae ?_
    filter_upwards [ScoreWeight.h1_ae h] with x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · simp [qDens, ← h0]
    refine le_liminf_of_le (h := ?_)
    filter_upwards [eventually_gt_atTop 0, ((div_right_tendsto h0).comp
      (hm.vanishes h)).eventually h1] with l hl h2
    have ht := (hm l hl).1
    rw [show F l x = _ from ite_eq_left ht, rightStart_scaled h0.le ht, ← ENNReal.ofReal_mul hd.le,
      mul_comm d]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 (qDens_nonneg h0.le))
  have hlim : Tendsto (fun l => l * (T l)^(1/6:ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_gt_atTop 0, eventually_lt_of_lt_liminf
      ((ENNReal.ofReal_lt_top (r := b)).trans_le hinf)] with l hl hb
    obtain ⟨ht,hm'⟩ := hm l hl
    refine ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < l*(T l)^(1/6:ℝ))).mp
      (hb.trans_eq ?_)).le
    have hi := ((startDens_int h ht).congr ((startDens_right h ht).mono fun _ hx => hx.symm)).const_mul ((T l)^(1/6:ℝ))
    have he : ∫ x, rightStart f (T l) x ∂unitVol = l := by
      rw [integral_congr_ae (startDens_right h ht), ← unit_integral]
      exact startDens_total h ht hm'
    simp only [F, ite_eq_left ht]
    rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_const_mul, he, mul_comm l]
    obtain ⟨_,_,hbound⟩ := rightU_bound
    filter_upwards [ScoreWeight.h1_ae h] with x hx
    rw [rightStart_scaled hx.1 ht]
    rcases hx.1.eq_or_lt with h0 | h0
    · simp [← h0]
    exact mul_nonneg (qDens_nonneg h0.le) (hbound _ (div_pos ht h0)).1
  exact hlim

/-- With infinite Q, supporting prices decay more slowly than the sixth power.
The lower slope bound and Fatou suffice, independently of the exact price law. -/
theorem Maximizes.large_budget_slow {f T : ℝ → ℝ} (hm : Maximizes f T)
    (h : H1Density f) (hQ : budgetQ f = ⊤) :
    Tendsto (fun l => l^6 * T l) atTop atTop := by
  have hlim := hm.scale_slow h hQ
  refine ((tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  simp only [Function.comp_apply]
  rw [mul_pow, ← Real.rpow_mul_natCast (hm l hl).1.le]
  norm_num

end OracleCount.PseudoRegular
