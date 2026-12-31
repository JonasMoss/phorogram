module
public import GridCounts.StableVisitSectionRecord
import Mathlib.Tactic

/-! # Two cuts through a pair of paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Exchange the intervening sections. Only the two pairs of edges at
the cuts survive in the total fee difference. No knot must be shared.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x y : ℕ → ℝ} {a b c d j m : ℕ}

theorem visit_connect {l r a b : ℝ} (hy : Route S l r y m) (ha : a ∈ S) (hb : b ∈ S)
    (hcd : c ≤ d) (hdm : d ≤ m) (hl : a < y c) (hr : y d < b) (F : ℝ → ℝ → ℝ) :
    ∃ v, Route S a b v (d-c+2) ∧ pathCost F v 0 (d-c+2) =
      F a (y c) + pathCost F y c d + F (y d) b := by
  let v (i : ℕ) := if i = 0 then a else if i ≤ d-c+1 then y (c+(i-1)) else b
  have h₀ : v 0 = a := by simp [v]
  have h₁ : v (d-c+2) = b := by simp [v]
  have hv (i) (hi : i ≤ d-c) : v (1+i) = y (c+i) := by
    rw [add_comm 1]
    simp [v,hi]
  have hd : v (d-c+1) = y d := by
    rw [add_comm,hv _ le_rfl,Nat.add_sub_of_le hcd]
  have hmem (i : ℕ) (hi : i ≤ d-c+2) : v i ∈ S := by
    unfold v
    split
    · exact ha
    split
    · exact hy.mem _ (by omega)
    exact hb
  have hinc (i : ℕ) (hi : i < d-c+2) : v i < v (i+1) := by
    by_cases h : i = 0
    · rw [h,h₀,show 0+1 = 1+0 by rfl,hv _ (Nat.zero_le _)]
      exact hl
    by_cases h' : i = d-c+1
    · rwa [h',hd,h₁]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [show i.succ = 1+i by omega,Nat.add_assoc 1 i 1,
      hv _ (by omega),hv _ (by omega),← Nat.add_assoc c i 1]
    exact hy.inc _ (by omega)
  have hp : pathCost F v 1 (d-c+1) = pathCost F y c d := by
    simpa only [Nat.add_sub_of_le hcd,add_comm 1 (d-c)] using
      pathCost_shift F (x := v) (y := y) (a := 1) (b := c) (m := d-c) hv
  have hf : pathCost F v 0 (d-c+2) = F (a) (y c) + pathCost F y c d + F (y d) (b) := by
    rw [← pathCost_add F v (Nat.zero_le (d-c+1)) (Nat.le_succ _),
      ← pathCost_add F v (Nat.zero_le 1) (by omega : 1 ≤ d-c+1),hp,
      pathCost_single F v (d-c+1),hd,h₁]
    have hhead := pathCost_single F v 0
    have hone : v 1 = y c := hv 0 (Nat.zero_le _)
    rw [hhead,h₀,hone]
  exact ⟨v,⟨h₀,h₁,hmem,hinc⟩,hf⟩

def visitCrossFee (F : ℝ → ℝ → ℝ) (a b c d : ℝ) :=
  F a d + F c b - (F a b + F c d)

theorem visit_path_ends (F : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (hab : a < b) :
    pathCost F x a (b+1) = F (x a) (x (a+1)) + pathCost F x (a+1) b +
      F (x b) (x (b+1)) := by
  rw [← pathCost_add F x hab.le (Nat.le_succ b),
    ← pathCost_add F x (Nat.le_succ a) hab,pathCost_single,pathCost_single]

theorem visit_path_slice (F : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (hab : a ≤ b) :
    pathCost F (fun i => x (a+i)) 0 (b-a) = pathCost F x a b := by
  simpa only [Nat.zero_add,Nat.add_sub_of_le hab] using
    pathCost_shift F (x:=fun i => x (a+i)) (y:=x) (a:=0) (b:=a) (m:=b-a) (fun i _ => by simp)

theorem visit_cross_join {l r : ℝ} (hx : Route S l r x j) (hy : BestPath S F y m)
    (hab : a < b) (hb : b < j) (hcd : c < d) (hd : d < m)
    (ha₁ : x a < y (c+1)) (ha₂ : y c < x (a+1))
    (hb₁ : x b < y (d+1)) (hb₂ : y d < x (b+1)) :
    ∃ z, Route S (x a) (x (b+1)) z (d-c+1) ∧
      pathCost F z 0 (d-c+1) - pathCost F x a (b+1) ≤
        visitCrossFee F (x a) (x (a+1)) (y c) (y (c+1)) +
        visitCrossFee F (x b) (x (b+1)) (y d) (y (d+1)) := by
  obtain ⟨z,hz,ez⟩ := visit_connect (hy.route rfl rfl) (hx.mem a (by omega))
    (hx.mem (b+1) hb) (show c+1 ≤ d from hcd) hd.le ha₁ hb₂ F
  obtain ⟨q,hq,eq⟩ := visit_connect hx (hy.mem c (by omega)) (hy.mem (d+1) hd)
    (show a+1 ≤ b from hab) hb.le ha₂ hb₁ F
  have hc : c ≤ d+1 := by omega
  have hm := (hy.restrict hc hd).best q _ hq.left
    (hq.right.trans (congrArg y (Nat.add_sub_of_le hc).symm)) hq.mem hq.inc
  rw [visit_path_slice F y hc,eq,visit_path_ends F y hcd] at hm
  rw [show d-(c+1)+2 = d-c+1 by omega] at hz ez
  refine ⟨z,hz,?_⟩
  rw [ez,visit_path_ends F x hab]
  unfold visitCrossFee
  linarith only [hm]

end OracleCount.GridCone
