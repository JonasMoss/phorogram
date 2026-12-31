module
public import GridCounts.StableCrossExchange
import Mathlib.Tactic

/-! # Replacing part of an optimal route between shared sites

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. The full excess after one replacement is exactly the
sum of the competing edge excesses inside the replacement.
The rest of the competing route can have arbitrary cost.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r : ℝ} {F : ℝ → ℝ → ℝ}
  {x y : ℕ → ℝ} {j m a b c d : ℕ}

/-- Reduced costs telescope on any subinterval of indices. -/
theorem edgeExcess_segment (S : Set ℝ) (l : ℝ) (F : ℝ → ℝ → ℝ) (y : ℕ → ℝ) (hcd : c ≤ d) :
    (∑ t ∈ Finset.Ico c d, edgeExcess S l F (y t) (y (t+1))) =
      pathCost F y c d - (segmentValue S l (y d) F - segmentValue S l (y c) F) := by
  simp_rw [edgeExcess,show ∀ v w z : ℝ, v+w-z = w-(z-v) by intros; ring]
  rw [Finset.sum_sub_distrib,Finset.sum_Ico_sub (fun i => segmentValue S l (y i) F) hcd]
  rfl

theorem Route.optimum_segment (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hb : BestPath S F x j) (hab : a ≤ b) (hbj : b ≤ j) :
    pathCost F x a b = segmentValue S l (x b) F - segmentValue S l (x a) F := by
  rw [← sub_eq_zero,← edgeExcess_segment S l F x hab]
  exact Finset.sum_eq_zero fun i hi => hx.edgeExcess_zero hs hb
    ((Finset.mem_Ico.mp hi).2.trans_le hbj)

theorem Route.optimum_cost (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hb : BestPath S F x j) : pathCost F x 0 j = segmentValue S l r F := by
  rw [← sub_eq_zero,← hx.edgeExcess_sum F]
  exact Finset.sum_eq_zero fun i hi => hx.edgeExcess_zero hs hb (Finset.mem_range.mp hi)

/-- Keep the vertices of y from c to d and the two outside pieces of x. -/
theorem splice_excess (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hb : BestPath S F x j) (hy : Route S l r y m) (hab : a ≤ b) (hbj : b ≤ j)
    (hcd : c ≤ d) (hdm : d ≤ m) (hl : x a = y c) (hr : x b = y d) :
    ∃ z : ℕ → ℝ, Route S l r z (a+(d-c)+(j-b)) ∧
      (∀ i ≤ d-c, z (a+i) = y (c+i)) ∧
      pathCost F z 0 (a+(d-c)+(j-b)) - segmentValue S l r F =
        ∑ t ∈ Finset.Ico c d, edgeExcess S l F (y t) (y (t+1)) := by
  let v (i : ℕ) := y (c+i)
  have h₀ : v 0 = x a := hl.symm
  have h₁ : v (d-c) = x b := by simp [v,Nat.add_sub_of_le hcd,hr]
  have hmem (i : ℕ) (hi : i ≤ d-c) : v i ∈ S := hy.mem _ (by omega)
  have hinc (i : ℕ) (hi : i < d-c) : v i < v (i+1) := by
    unfold v
    rw [← Nat.add_assoc]
    exact hy.inc _ (by omega)
  obtain ⟨z,hz₀,hz₁,hzm,hzi,_,hz,_,he⟩ := hb.splice_path hab hbj v (d-c) h₀ h₁ hmem hinc
  refine ⟨z,⟨hz₀.trans hx.left,hz₁.trans hx.right,hzm,hzi⟩,hz,?_⟩
  have hv : pathCost F v 0 (d-c) = pathCost F y c d := by
    simpa only [Nat.zero_add,Nat.add_sub_of_le hcd] using
      pathCost_shift F (x := v) (y := y) (a := 0) (b := c) (m := d-c)
        (fun i _ => by simp [v])
  rw [he,hv,edgeExcess_segment S l F y hcd,← hl,← hr,← hx.optimum_segment hs hb hab hbj,
    ← hx.optimum_cost hs hb]
  linarith only [pathCost_add F x (Nat.zero_le a) hab,pathCost_add F x (Nat.zero_le b) hbj]

end OracleCount.GridCone
