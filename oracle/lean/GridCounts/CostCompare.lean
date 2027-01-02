module
public import GridCounts.CostClose
public import GridCounts.CostPath
public import GridCounts.CostCenterBound
public import GridCounts.CostError
import Mathlib.Tactic

/-! # Comparing window costs at any minimizer

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
First change the target on the original chain. Then change the path
against the new target. The offset depends only on the two problems.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {M N g q : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}
  {A B D p L ρ ω : ℝ}

theorem BestPath.mass_change (hx : BestPath S (histogramFee M g p) x n)
    (hg : BoundedSlope A B D g) (hq : BoundedSlope A B D q)
    (hm : MassClose A B ρ M N) (hr : 0 ≤ ρ)
    (ha : x 0 = A) (hb : x n = B) (hL : 0 < L) (hmesh : ∀ i < n, 1/L ≤ x (i+1)-x i) :
    |pathCost (histogramFee (costCenter N A B) (targetCenter q A) 0) x 0 n -
      pathCost (histogramFee (costCenter M A B) (targetCenter q A) 0) x 0 n| ≤
      4*ρ*(6*D*(B-A)+n*√(2*max (-p) 0*L)) + 16*ρ^2*L*n := by
  have hy := hx.cost_center hg.cont ha hb
  have hv := hy.residual_variation hg.target_center hq.target_center ha hb hL hmesh
  have hd (i : ℕ) (hi : i ≤ n) :
      |costCenter N A B (x i) - costCenter M A B (x i)| ≤ 2*ρ :=
    hm.center ⟨ha.symm.trans_le (hx.ordered (Nat.zero_le i) hi),(hx.ordered hi le_rfl).trans_eq hb⟩
  refine (cost_path_change hq.target_center.cont ha hb hx.inc hL hmesh
    (by simp [costCenter]) (by rw [cost_center_right,cost_center_right]) hd).trans ?_
  rw [show 2*(2*ρ) = 4*ρ by ring,show 4*(2*ρ)^2 = 16*ρ^2 by ring,
    show (6:ℝ)*D = 4*D+2*D by ring]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hv (by positivity)) _

theorem BestPath.target_change (hx : BestPath S (histogramFee M g p) x n)
    (hg : BoundedSlope A B D g) (hq : BoundedSlope A B D q)
    (hw : BoundedSlope A B ω (g-q)) (ha : x 0 = A) (hb : x n = B) :
    |pathCost (histogramFee (costCenter M A B) (targetCenter q A) 0) x 0 n -
      pathCost (histogramFee (costCenter M A B) (targetCenter g A) 0) x 0 n| ≤
      ω*(B-A)*(D^2*(B-A)^3+n*max (-p) 0+(B-A)) + (B-A)*(ω*(B-A))^2 := by
  have hab := ha.symm.trans_le ((hx.ordered (Nat.zero_le n) le_rfl).trans_eq hb)
  have hη := mul_nonneg hw.nonneg (sub_nonneg.mpr hab)
  rw [abs_sub_comm]
  refine (GridCone.target_change _ hg.target_center.cont hq.target_center.cont hη
    (fun _ ht => target_shift hw ht) hx.inc ha hb).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (hx.cost_center_bound hg ha hb) _) hη) _

/-- The optimality hypothesis may contain a price. Both costs being compared omit it. -/
theorem BestPath.step_cost (hx : BestPath S (histogramFee M g p) x n)
    (hg : BoundedSlope A B D g) (hq : BoundedSlope A B D q)
    (hw : BoundedSlope A B ω (g-q)) (hm : MassClose A B ρ M N) (hr : 0 ≤ ρ)
    (ha : x 0 = A) (hb : x n = B) (hL : 0 < L) (hmesh : ∀ i < n, 1/L ≤ x (i+1)-x i) :
    |pathCost (histogramFee N q 0) x 0 n - pathCost (histogramFee M g 0) x 0 n -
      (costOffset N q A B - costOffset M g A B)| ≤ stepError D (B-A) p L ρ ω n := by
  rw [pathCost_center N hq.cont ha hb hx.inc,pathCost_center M hg.cont ha hb hx.inc,
    add_sub_add_comm,add_sub_cancel_right]
  exact (abs_sub_le _ (pathCost (histogramFee (costCenter M A B) (targetCenter q A) 0) x 0 n)
    _).trans (add_le_add (hx.mass_change hg hq hm hr ha hb hL hmesh)
      (hx.target_change hg hq hw ha hb))

end OracleCount.GridCone
