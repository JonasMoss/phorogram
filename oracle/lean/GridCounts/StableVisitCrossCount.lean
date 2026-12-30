module
public import GridCounts.StableVisitCrossJoin
import Mathlib.Tactic

/-! # Count differences without common endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The competitor can have entirely different endpoints. On a common
record the price-adjusted cost of replacing the section is at most
the sum of two fees for crossing from one path to the other.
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

theorem visitSectionBudget.cross (hg : visitSectionBudget S W D x j v G)
    (hx : Route S l r x j) (hab : a < b) (hb : b < j) (hD : x (b+1) - x a ≤ D)
    {e f : ℝ} (hs : T ⊆ S) (hm : ∀ i, a ≤ i → i ≤ b+1 → x i ∈ T)
    (he : ∀ z ∈ T, V z = W z - (e + f*z))
    (hp : |p| ≤ v) (hy : BestPath T (fee V id p) y m)
    (hcd : c < d) (hd : d < m)
    (ha₁ : x a < y (c+1)) (ha₂ : y c < x (a+1))
    (hb₁ : x b < y (d+1)) (hb₂ : y d < x (b+1)) :
    v*(|((b-a:ℕ):ℝ)-((d-c:ℕ):ℝ)| - (G (b+1) - G a)) ≤
      visitCrossFee (fee V id p) (x a) (x (a+1)) (y c) (y (c+1)) +
      visitCrossFee (fee V id p) (x b) (x (b+1)) (y d) (y (d+1)) := by
  let X := fun i => x (a+i)
  have ox : Route T (x a) (x (b+1)) X (b-a+1) :=
    ⟨rfl,by simp [X,← Nat.add_assoc,Nat.add_sub_of_le hab.le],
      fun i hi => hm _ (by omega) (by omega),fun i hi => hx.inc _ (by omega)⟩
  have e₁ : X (b-a) = x b := by simp [X,Nat.add_sub_of_le hab.le]
  have e₂ : X (b-a+1) = x (b+1) := ox.right
  obtain ⟨z,hz,hle⟩ := visit_cross_join ox hy (Nat.sub_pos_of_lt hab)
    (Nat.lt_succ_self _) hcd hd ha₁ ha₂ (e₁.trans_lt hb₁) (hb₂.trans_eq e₂.symm)
  rw [e₁,e₂,visit_record_cost he hz.mem hz.inc,visit_record_cost he ox.mem ox.inc,
    hz.left,hz.right,ox.left,ox.right,add_sub_add_right_eq_sub] at hle
  have hz' : Route S (x a) (x (b+1)) z (d-c+1) :=
    ⟨hz.left,hz.right.trans e₂,fun i hi => hs (hz.mem i hi),hz.inc⟩
  have h := hg.2.2 (show a ≤ b+1 by omega) hb (.inl hD) hz' hp
  rw [show b+1-a = b-a+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one,
    add_sub_add_right_eq_sub] at h
  exact h.trans hle

end OracleCount.GridCone
