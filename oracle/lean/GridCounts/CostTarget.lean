module
public import GridCounts.WindowAdjacent
import Mathlib.Tactic

/-! # Changing the target on a fixed window

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1). Removing
the target values at the left end converts the slope error to a
uniform error. A weighted square estimate controls the loss difference
independently of the number of bins.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {g q : ℝ → ℝ} {A B ω η a b : ℝ} {x : ℕ → ℝ} {n : ℕ}

theorem target_shift (h : BoundedSlope A B ω (g-q)) {t : ℝ} (ht : t ∈ Icc A B) :
    |g t - g A - (q t - q A)| ≤ ω*(B-A) := by
  rw [sub_sub_sub_comm]
  change |(g-q) t-(g-q) A| ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 A) h.nonneg)
  rcases ht.1.eq_or_lt with he|hlt
  · simp [he]
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (g-q) hlt
    (h.cont.mono (Icc_subset_Icc_right ht.2)) (h.diff.mono (Ioo_subset_Ioo_right ht.2))
  have h' := h.bound z (Ioo_subset_Ioo_right ht.2 hz)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hlt)] at h'
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp h'

private theorem target_square {u v : ℝ} (hη : 0 ≤ η) (h : |u-v| ≤ η) :
    |u^2-v^2| ≤ η*(u^2+1)+η^2 := by
  have h₁ : |u| * 2 ≤ u^2+1 := by nlinarith [sq_abs u, sq_nonneg (|u|-1)]
  have h₂ : |u+v| ≤ u^2+1+η := by
    rw [show u+v = u+u-(u-v) by ring]
    linarith only [abs_sub (u+u) (u-v),abs_add_le u u,h,h₁]
  rw [show u^2-v^2 = (u-v)*(u+v) by ring,abs_mul]
  exact (mul_le_mul h h₂ (abs_nonneg _) hη).trans_eq (by ring)

private theorem target_interval (v : ℝ) (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hη : 0 ≤ η) (hclose : ∀ t ∈ Icc a b, |g t-q t| ≤ η) :
    |(∫ t in a..b, (v-g t)^2) - ∫ t in a..b, (v-q t)^2| ≤
      η*((∫ t in a..b, (v-g t)^2) + (b-a)) + (b-a)*η^2 := by
  have hg' : IntervalIntegrable (fun t => (v-g t)^2) volume a b :=
    ((continuousOn_const.sub hg).pow 2).intervalIntegrable_of_Icc hab
  have hq' : IntervalIntegrable (fun t => (v-q t)^2) volume a b :=
    ((continuousOn_const.sub hq).pow 2).intervalIntegrable_of_Icc hab
  have hi := hg'.add (intervalIntegrable_const (c := (1:ℝ)))
  rw [← intervalIntegral.integral_sub hg' hq']
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  refine (intervalIntegral.integral_mono_on hab (hg'.sub hq').abs
    ((hi.const_mul η).add (intervalIntegrable_const (c := η^2))) ?_).trans_eq ?_
  · intro t ht
    apply target_square hη
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hclose t ht
  · rw [intervalIntegral.integral_add (hi.const_mul η) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hg' intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp

/-- The bound uses the cost with the original target and holds for every partition. -/
theorem target_change (M : ℝ → ℝ) (hg : ContinuousOn g (Icc A B)) (hq : ContinuousOn q (Icc A B))
    (hη : 0 ≤ η) (hclose : ∀ t ∈ Icc A B, |g t-q t| ≤ η)
    (hi : ∀ i < n, x i < x (i+1)) (ha : x 0 = A) (hb : x n = B) :
    |pathCost (histogramFee M g 0) x 0 n - pathCost (histogramFee M q 0) x 0 n| ≤
      η * (pathCost (histogramFee M g 0) x 0 n + (B-A)) + (B-A)*η^2 := by
  have hm {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hi j hj).le
  have hc (i : ℕ) (h : i ∈ Finset.Ico 0 n) :
      |histogramFee M g 0 (x i) (x (i+1)) - histogramFee M q 0 (x i) (x (i+1))| ≤
        η*(histogramFee M g 0 (x i) (x (i+1)) + (x (i+1)-x i)) + (x (i+1)-x i)*η^2 := by
    have hn := (Finset.mem_Ico.mp h).2
    have hw : Icc (x i) (x (i+1)) ⊆ Icc A B :=
      Icc_subset_Icc (ha.symm.trans_le (hm (Nat.zero_le _) hn.le)) ((hm hn le_rfl).trans_eq hb)
    simp only [histogramFee,add_zero]
    exact target_interval _ (hi i hn).le (hg.mono hw) (hq.mono hw) hη
      (fun t ht => hclose t (hw ht))
  unfold pathCost
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hc).trans_eq ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.sum_mul,Finset.sum_Ico_sub x (Nat.zero_le n),hb,ha]

end OracleCount.GridCone
