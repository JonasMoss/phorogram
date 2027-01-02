module
public import GridCounts.StableVisitCrossCount
import Mathlib.Tactic

/-! # A local comparison on two different samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Restrict the second optimum to the sites on which the two samples
differ by a given affine function. It suffices to check this identity
on the knots of the two sections. Use the second sample for the fees.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x y : ℕ → ℝ} {a b c d j m : ℕ}
variable {T : Set ℝ} {l r p D v : ℝ} {W V : ℝ → ℝ} {G : ℕ → ℝ}

theorem visitSectionBudget.cross_samples (hg : visitSectionBudget S W D x j v G)
    (hx : Route S l r x j) (hab : a < b) (hb : b < j) (hD : x (b+1) - x a ≤ D)
    (hp : |p| ≤ v) (hy : BestPath S (fee V id p) y m) (hcd : c < d) (hd : d < m)
    {e f : ℝ} (he : ∀ i, a ≤ i → i ≤ b+1 → V (x i) = W (x i) - (e + f*x i))
    (hf : ∀ i, c ≤ i → i ≤ d+1 → V (y i) = W (y i) - (e + f*y i))
    (ha₁ : x a < y (c+1)) (ha₂ : y c < x (a+1))
    (hb₁ : x b < y (d+1)) (hb₂ : y d < x (b+1)) :
    v*(|((b-a:ℕ):ℝ)-((d-c:ℕ):ℝ)| - (G (b+1) - G a)) ≤
      visitCrossFee (fee V id p) (x a) (x (a+1)) (y c) (y (c+1)) +
      visitCrossFee (fee V id p) (x b) (x (b+1)) (y d) (y (d+1)) := by
  let T := {z ∈ S | V z = W z - (e + f*z)}
  let Y := fun i => y (c+i)
  have hm : ∀ i, a ≤ i → i ≤ b+1 → x i ∈ T :=
    fun i hi hi' => ⟨hx.mem i (hi'.trans hb),he i hi hi'⟩
  have oy : BestPath T (fee V id p) Y (d+1-c) := by
    have h := hy.restrict (show c ≤ d+1 by omega) hd
    exact ⟨fun i hi => ⟨h.mem i hi,hf _ (by omega) (by omega)⟩,h.inc,
      fun z n hl hr hz hi => h.best z n hl hr (fun i hi => (hz i hi).1) hi⟩
  have h₁ : Y (d-c) = y d := by simp [Y,Nat.add_sub_of_le hcd.le]
  have h₂ : Y (d-c+1) = y (d+1) := by simp [Y,← Nat.add_assoc,Nat.add_sub_of_le hcd.le]
  have h := hg.cross (T:=T) hx hab hb hD (fun _ h => h.1) hm (e:=e) (f:=f) (fun _ h => h.2)
    hp oy (Nat.sub_pos_of_lt hcd) (by omega) ha₁ ha₂ (hb₁.trans_eq h₂.symm) (h₁.trans_lt hb₂)
  rw [h₁,h₂,Nat.sub_zero] at h
  exact h

end OracleCount.GridCone
