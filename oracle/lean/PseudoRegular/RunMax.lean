module

public import PseudoRegular.RunOrder
public import PseudoRegular.StartDensity
import Information.Positive
import Mathlib.Tactic

/-! # Positivity and normalization of the optimal run intensity -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Budget

variable {f : ℝ → ℝ} {l : ℝ}

theorem weightQ_pos (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    0 < budgetQ f := by
  rw [budgetQ_eq h]
  refine bot_lt_iff_ne_bot.mpr fun hz => ?_
  have he := (lintegral_eq_zero_iff' (qDens_ae h)).mp hz
  have hj := Information.J_pos h hne
  rw [intervalIntegral.integral_of_le zero_le_one] at hj
  refine hj.ne (integral_eq_zero_of_ae ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioc, he] with x hx hx0
  rcases (h.nonneg x (Ioc_subset_Icc_self hx)).eq_or_lt with h0|h0
  · simp [← h0, Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num)]
  by_cases hd : deriv f x = 0
  · simp [hd, Real.zero_rpow (show (2/3:ℝ) ≠ 0 by norm_num)]
  have hq : 0 < qDens f x := by unfold qDens; positivity
  exact ((ENNReal.ofReal_pos.mpr hq).ne' hx0).elim

theorem capG_above_free (six : SixComparison) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hl : 0 < l) :
    runG f 0 < capG f l := by
  obtain ⟨c,_,hc,hp,_⟩ := priceU_order_of_six six
  obtain ⟨M,_,hM,hq⟩ := ENNReal.lt_iff_exists_real_btwn.mp (weightQ_pos h hne)
  have hm := ENNReal.ofReal_pos.mp hM
  obtain ⟨r,hr,hb⟩ := ((cap_gain_ge hc.le hp h hm.le hq).and (eventually_gt_atTop l)).exists
  rw [← runG_free] at hr
  have hp' : 0 < r := hl.trans hb
  exact (sub_pos.mp (lt_of_lt_of_le (by positivity) hr)).trans_le (capG_anti h hl hp' hb.le)

theorem positive_max_of_six (six : SixComparison) (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hl : 0 < l) :
    ∃ t, 0 < t ∧ (∀ s, 0 ≤ s → runG f s - l*s ≤ runG f t - l*t) ∧
      (∫ x in (0:ℝ)..1, startDens f t x) = l := by
  obtain ⟨t,ht,hm⟩ := runG_max h hl
  rcases ht.eq_or_lt with rfl|ht
  · have hh := capG_above_free six h hne hl
    rw [capG_eq le_rfl hm,mul_zero,sub_zero] at hh
    exact (lt_irrefl _ hh).elim
  exact ⟨t,ht,hm,startDens_total h ht hm⟩

end OracleCount.PseudoRegular
