module

public import PseudoRegular.RunCap
public import PseudoRegular.RunPolicy
public import PseudoRegular.RunSuper
import Mathlib.Tactic

/-! A common grid at three prices gives a feasible policy with slack. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot AlmostSure

variable {f : ℝ → ℝ} {l ε : ℝ} {K : ℕ → ℕ}
/-- Every budget has a best price. -/
theorem runs_bestPrice (h : H1Density f) (hl : 0 < l) : ∃ t, Budget.BestPrice (runG f) l t := by
  obtain ⟨t, ht, hm⟩ := runG_max h hl
  exact ⟨t, ht, hm, fun h0 => runG_slope h h0 hm⟩

/-- **Upper bound.** Some partition has few runs and a loss close to G(l). -/
theorem policy_few_runs (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) :
    Sure f fun n X => ∃ B, FreePartition B ∧ (runs B:ℝ) ≤ (l+ε) * (n:ℝ)^(1/3:ℝ) ∧
      n * histLoss f X B ≤ (capG f l + ε) * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨t, ht⟩ := runs_bestPrice h hl
  obtain ⟨p, q, r, δ, hp, hq, hr, hδ, h1⟩ := Budget.three_prices ht hl hε
  rw [capG_eq ht.nonneg ht.max]
  -- the same grid at all three prices
  obtain ⟨m, hm, h2, h3, h4⟩ := ((eventually_gt_atTop 0).and ((gridSum_sure h hp.le hδ).and
    ((gridSum_sure h hq hδ).and (gridSum_sure h hr hδ)))).exists
  refine (h2.and (h3.and h4)).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h2, h3, h4⟩
  unfold scale at h2 h3 h4
  obtain ⟨B, R, hB, hR, h5, h6⟩ := grid_policy h hm hn hp.le X
  obtain ⟨h7, h8⟩ := h1 ((n:ℝ)^(1/3:ℝ)) (n * histLoss f X B) R (by positivity) ((Nat.cast_nonneg _).trans hR)
    (by linarith [h6 q, (abs_le.1 h3).1]) (by linarith [h6 r, (abs_le.1 h4).1])
    (by linarith [(abs_le.1 h2).2])
  exact ⟨B, hB, hR.trans h7, h8⟩

theorem critical_sure_upper (h : H1Density f) (hl : 0 < l)
    (hk : CriticalRatio K l) (he : 0 < ε) :
    Sure f fun n X => (n:ℝ)^(2/3:ℝ)*runLoss f X (K n) ≤ capG f l + ε := by
  have hc := (capG_cont h).continuousAt (Ioi_mem_nhds hl)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos he)
  let r := min δ l / 2
  have hr : 0 < r := half_pos (lt_min hδ hl)
  have hrδ : r < δ := (half_lt_self (lt_min hδ hl)).trans_le (min_le_left _ _)
  have hrl : r < l := (half_lt_self (lt_min hδ hl)).trans_le (min_le_right _ _)
  have hm := hd (x := l-r) (by
    rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hr]; exact hrδ)
  rw [Real.dist_eq,abs_lt] at hm
  let e := min (r/2) (ε/2)
  have he' : 0 < e := lt_min (half_pos hr) (half_pos he)
  refine (policy_few_runs h (sub_pos.mpr hrl) he').mono ?_
  filter_upwards [eventually_gt_atTop 0,hk.eventually_const_lt (sub_lt_self l (half_pos hr))]
    with n hn hlo X ⟨B,hB,hc',hv⟩
  have ht := scale_pos hn
  have hn' : (0:ℝ) < n := by positivity

  have h2 := (lt_div_iff₀ ht).mp hlo
  have h3 : (runs B:ℝ) ≤ K n := hc'.trans ((mul_le_mul_of_nonneg_right
    (show l-r+e ≤ l-r/2 by linarith [show e ≤ r/2 from min_le_left _ _]) ht.le).trans h2.le)
  have h4 := mul_le_mul_of_nonneg_left (runLoss_le f X hB (Nat.cast_le.mp h3)) hn'.le
  have h7 := mul_le_mul_of_nonneg_right
    (show capG f (l-r)+e ≤ capG f l+ε by linarith [hm.2,show e ≤ ε/2 from min_le_right _ _]) ht.le
  refine le_of_mul_le_mul_right ?_ ht
  rw [mul_right_comm,← scale_sq, ← pow_succ, scale_cube]
  exact h4.trans (hv.trans h7)

end OracleCount.PseudoRegular
