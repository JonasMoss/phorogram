module
public import GridCounts.ConeForce
import Mathlib.Tactic

/-! # Reading an optimal segment from affine residuals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The residuals need only be specified at the recorded sites. Subtracting
a common affine function changes all route costs by the same endpoint
term, even for signed prices and competitors of different lengths.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S T : Set ℝ} {W V : ℝ → ℝ} {c d v : ℝ} {x : ℕ → ℝ} {j a b : ℕ}

theorem visit_record_cost (hv : ∀ z ∈ T, V z = W z - (c + d*z))
    (hm : ∀ i ≤ j, x i ∈ T) (hi : ∀ i < j, x i < x (i+1)) (v : ℝ) :
    let h := fun z => d^2*z - 2*d*W z
    pathCost (fee V id v) x 0 j = pathCost (fee W id v) x 0 j + (h (x j) - h (x 0)) := by
  intro h
  unfold pathCost
  rw [← sum_Ico_sub (fun i => h (x i)) (Nat.zero_le j),← sum_add_distrib]
  refine sum_congr rfl fun i hmem => ?_
  have hij := (mem_Ico.mp hmem).2
  have hw := sub_pos.mpr (hi i hij)
  simp only [fee,energy,h,hv _ (hm i hij.le),hv _ (hm _ hij)]
  field_simp
  ring

theorem BestPath.visit_record_section (ox : BestPath S (fee W id v) x j)
    (ha : a ≤ b) (hb : b ≤ j) (hs : T ⊆ S) (hm : ∀ i, a ≤ i → i ≤ b → x i ∈ T)
    (hv : ∀ z ∈ T, V z = W z - (c + d*z)) :
    BestPath T (fee V id v) (fun i => x (a+i)) (b-a) := by
  have hx := ox.restrict ha hb
  have ht : ∀ i ≤ b-a, x (a+i) ∈ T := fun i hi => hm _ (by omega) (by omega)
  refine ⟨ht,hx.inc,?_⟩
  intro y m hl hr hy hi
  rw [visit_record_cost (x:=fun i => x (a+i)) hv ht hx.inc,
    visit_record_cost hv hy hi,hl,hr]
  exact add_le_add_left (hx.best y m hl hr (fun i h => hs (hy i h)) hi) _

end OracleCount.GridCone
