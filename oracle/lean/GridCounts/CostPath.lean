module
public import GridCounts.CostAbel
public import GridCounts.CostVariation
import Mathlib.Tactic

/-! # Uniform changes in the cumulative mass on a fixed chain

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
Hold the target fixed. The linear coefficient on a bin is twice
the difference between its fitted height and the mean target.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {a b A B L ε : ℝ} {M N q : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}

/-- Expand the fee in the change of mass on the bin. -/
theorem cost_bin_change (M N : ℝ → ℝ) (hab : a < b) (hq : ContinuousOn q (Icc a b)) :
    let d := (N b - M b) - (N a - M a)
    histogramFee N q 0 a b - histogramFee M q 0 a b =
      2 * ((chordSlope M a b - binMean q a b) * d) + d^2/(b-a) := by
  intro d
  let u := chordSlope M a b
  let v := chordSlope N a b
  have hi (z : ℝ) : IntervalIntegrable (fun t => (z - q t)^2) volume a b :=
    ((continuousOn_const.sub hq).pow 2).intervalIntegrable_of_Icc hab.le
  have hc : IntervalIntegrable (fun t => (2*(v-u))*q t) volume a b :=
    (continuousOn_const.mul hq).intervalIntegrable_of_Icc hab.le
  have he (t : ℝ) : (v - q t)^2 - (u - q t)^2 = (v^2-u^2) - (2*(v-u))*q t := by ring
  unfold histogramFee
  rw [add_zero,add_zero]
  change (∫ z in a..b, (v-q z)^2) - (∫ z in a..b, (u-q z)^2) = _
  rw [← intervalIntegral.integral_sub (hi v) (hi u)]
  simp_rw [he]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hc,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
  unfold u v chordSlope binMean d
  have := (sub_pos.mpr hab).ne'
  field_simp
  ring

theorem cost_path_change (hq : ContinuousOn q (Icc A B))
    (ha : x 0 = A) (hb : x n = B) (hi : ∀ i < n, x i < x (i+1))
    (hL : 0 < L) (hmesh : ∀ i < n, 1/L ≤ x (i+1)-x i)
    (h0 : N A = M A) (hn : N B = M B) (hd : ∀ i ≤ n, |N (x i) - M (x i)| ≤ ε) :
    |pathCost (histogramFee N q 0) x 0 n - pathCost (histogramFee M q 0) x 0 n| ≤
      2*ε*residualVariation M q x n + 4*ε^2*L*n := by
  let s := fun i => chordSlope M (x i) (x (i+1)) - binMean q (x i) (x (i+1))
  let d := fun i => N (x i) - M (x i)
  have hm {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hi j hj).le
  rw [pathCost,pathCost,Nat.Ico_zero_eq_range,← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (cost_perturbation (d := d) (l := fun i => x (i+1)-x i)
    s (by simp [d,ha,h0]) (by simp [d,hb,hn]) hL hmesh hd)
  congr 1
  refine Finset.sum_congr rfl fun i hi' => ?_
  have hin := Finset.mem_range.mp hi'
  exact cost_bin_change M N (hi i hin) (hq.mono (Icc_subset_Icc
    (ha.symm.trans_le (hm (Nat.zero_le _) hin.le)) ((hm hin le_rfl).trans_eq hb)))

end OracleCount.GridCone
