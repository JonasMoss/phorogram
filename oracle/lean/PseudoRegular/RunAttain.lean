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
/-- **Upper bound.** Some partition has few runs and a loss close to G(l). -/
theorem policy_few_runs (h : H1Density f) (hl : 0 < l) (hε : 0 < ε) :
    Sure f fun n X => ∃ B, FreePartition B ∧ (runs B:ℝ) ≤ (l+ε) * (n:ℝ)^(1/3:ℝ) ∧
      n * histLoss f X B ≤ (capG f l + ε) * (n:ℝ)^(1/3:ℝ) := by
  obtain ⟨t₀, ht, hm⟩ := runG_max h hl
  rw [capG_eq ht hm]
  rcases ht.eq_or_lt with rfl | ht0
  · -- At zero use the nearby positive price to control the paid count.
    set η := min 1 (ε/(2*(l+1))) with hη
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    have hηε : l*η + η ≤ ε/2 := by
      have h1 : η ≤ ε/(2*(l+1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hη1 : η ≤ 1 := min_le_left _ _
    have hδ : 0 < ε*η/4 := by positivity
    obtain ⟨q,hq,hp,hz⟩ := ((eventually_gt_atTop 0).and
      ((gridSum_sure h hη0.le hδ).and (gridSum_sure h le_rfl hδ))).exists
    refine (hp.and hz).mono ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h1,h2⟩
    set T := (n:ℝ)^(1/3:ℝ)
    unfold scale at h1 h2
    have hT0 : 0 ≤ T := by positivity
    obtain ⟨B,R,hB,hR,h3,hz'⟩ := grid_policy h hq hn hη0.le X
    have h4 := hz' 0
    have h5 := mul_le_mul_of_nonneg_right (hm η hη0.le) hT0
    have h6 := abs_le.mp h1
    have h7 := abs_le.mp h2
    have h8 := mul_nonneg hη0.le ((Nat.cast_nonneg _).trans hR)
    refine ⟨B, hB, ?_, ?_⟩
    · refine hR.trans (le_of_mul_le_mul_left ?_ hη0)
      linarith [h6.2, h7.1]
    · have h9 := mul_le_mul_of_nonneg_right hηε hT0
      have h10 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1 hε.le) hT0
      linarith [h6.2, mul_nonneg hη0.le hT0]
  · -- Compare the same policy at both neighboring prices.
    set e := ε/(t₀+2) with he
    have he0 : 0 < e := by positivity
    have he1 : (t₀+2)*e = ε := by rw [he]; field_simp
    obtain ⟨η, hη0, hηt, hη1, hp, hq⟩ := Budget.slope_step (runG_slope h ht0 hm) ht0
      (show 0 < e/4 by positivity)
    have hδ : 0 < e*η/8 := by positivity
    obtain ⟨q,hpos,hd,hu,hlow⟩ := ((eventually_gt_atTop 0).and
      ((gridSum_sure h ht hδ).and ((gridSum_sure h (show 0 ≤ t₀+η by positivity) hδ).and
      (gridSum_sure h (show 0 ≤ t₀-η by linarith) hδ)))).exists
    refine (hd.and (hu.and hlow)).mono ?_
    filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h1,h2,h3⟩
    set T := (n:ℝ)^(1/3:ℝ)
    unfold scale at h1 h2
    have hT0 : 0 ≤ T := by positivity
    unfold scale at h3
    obtain ⟨B,R,hB,hR,h4,hpol⟩ := grid_policy h hpos hn ht X
    have k1 := hpol (t₀+η)
    have k2 := hpol (t₀-η)
    have k3 := mul_le_mul_of_nonneg_right hp hT0
    have k4 := mul_le_mul_of_nonneg_right hq hT0
    rw [abs_le] at h1 h2 h3
    have c1 : (l-e)*T ≤ R := by
      refine le_of_mul_le_mul_left ?_ hη0
      linarith [h1.2, h2.1]
    have c2 : R ≤ (l+e)*T := by
      refine le_of_mul_le_mul_left ?_ hη0
      linarith [h1.2, h3.1]
    have heε : e ≤ ε := by linarith [mul_nonneg ht he0.le]
    refine ⟨B, hB, (hR.trans c2).trans (by gcongr), ?_⟩
    have c3 := mul_le_mul_of_nonneg_left c1 ht
    have c4 : e*η*T ≤ e*T := by
      have := mul_le_mul_of_nonneg_left hη1 (mul_nonneg he0.le hT0)
      linarith
    rw [← he1]
    linarith [h1.2, mul_nonneg he0.le hT0]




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
