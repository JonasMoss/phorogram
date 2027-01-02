module
public import GridCounts.CostCompare
public import GridCounts.CostRate
import Mathlib.Tactic

/-! # One offset for all minimizers on both sides

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
The count factor is explicit, so the comparison itself needs no
probabilistic moment hypothesis.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {M N g q : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}
  {A B D p L ρ ω : ℝ}

theorem stepError_zero_le (D w p ω : ℝ) (n : ℕ) (hr : 0 ≤ ρ)
    (ho : 0 ≤ ω) (hw : 0 ≤ w) :
    stepError D w 0 L ρ ω n ≤ stepError D w p L ρ ω n := by
  simp only [stepError,neg_zero,max_self,mul_zero,zero_mul,Real.sqrt_zero,add_zero]
  have hm : 0 ≤ max (-p) 0 := le_max_right _ _
  gcongr <;> exact le_add_of_nonneg_right (by positivity)

theorem step_cost_both
    (hx : BestPath S (histogramFee M g 0) x n ∨ BestPath S (histogramFee N q p) x n)
    (hg : BoundedSlope A B D g) (hq : BoundedSlope A B D q)
    (hw : BoundedSlope A B ω (g-q)) (hm : MassClose A B ρ M N) (hr : 0 ≤ ρ)
    (ha : x 0 = A) (hb : x n = B) (hL : 0 < L) (hmesh : ∀ i < n, 1/L ≤ x (i+1)-x i) :
    |pathCost (histogramFee N q 0) x 0 n - pathCost (histogramFee M g 0) x 0 n -
      (costOffset N q A B - costOffset M g A B)| ≤ stepError D (B-A) p L ρ ω n := by
  rcases hx with hx|hx
  · have hab := ha.symm.trans_le ((hx.ordered (Nat.zero_le n) le_rfl).trans_eq hb)
    exact (hx.step_cost hg hq hw hm hr ha hb hL hmesh).trans
      (stepError_zero_le D (B-A) p ω n hr hw.nonneg (sub_nonneg.mpr hab))
  · rw [← abs_neg]
    convert hx.step_cost hq hg hw.reverse_sub hm.symm hr ha hb hL hmesh using 2
    ring

/-- A deterministic count factor, with no rounding convention needed. -/
def stepCount (L : ℝ) (n : ℕ) : ℝ := 1 + n/L^((1:ℝ)/5)

theorem step_count_bound (hL : 0 < L) (n : ℕ) :
    1 ≤ stepCount L n ∧ (n:ℝ) ≤ stepCount L n * L^((1:ℝ)/5) := by
  unfold stepCount
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  exact le_add_of_nonneg_left (by positivity)

end OracleCount.GridCone
