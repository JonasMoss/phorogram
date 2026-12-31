module
public import GridCounts.StableVisitResetClean
import Mathlib.Tactic

/-! # A strict unpriced improvement requires a large price allowance

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Splice one minimizing segment into the signed optimum. If its cost
is close, every regular knot of each path is present in the other.
Equal counts would cancel the price exactly.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}

theorem visitTurnCover.reset_price (hc : visitTurnCover S l r v s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hg : 0 < γ)
    (hx : Route S l r x j) (ox : BestPath S (fee W id v) x j)
    (hab : a ≤ b) (hb : b ≤ j) (hcd : c ≤ d)
    (hl : y c = x a) (hr : y d = x b)
    (h₁ : visitResetClean N W s R x a b) (h₂ : visitResetClean N W s R y c d)
    (ho : BestPath S (fee W id 0) (fun i => y (c+i)) (d-c))
    (hn : ¬ BestPath S (fee W id 0) (fun i => x (a+i)) (b-a)) :
    γ < ((↑(b-a):ℝ)+↑(d-c))*|v| := by
  let A := fun i => x (a+i)
  let B := fun i => y (c+i)
  have hx' : Route S (x a) (x b) A (b-a) :=
    (ox.restrict hab hb).route rfl (by simp [Nat.add_sub_of_le hab])
  have hy' : Route S (x a) (x b) B (d-c) :=
    ho.route hl (by simp [Nat.add_sub_of_le hcd,hr])
  have hopt : pathCost (fee W id 0) B 0 (d-c) < pathCost (fee W id 0) A 0 (b-a) := by
    by_contra! h
    refine hn ⟨hx'.mem,hx'.inc,?_⟩
    intro f n h₀ h₁ hm hi
    exact h.trans (ho.best f n (h₀.trans (hx'.left.trans hy'.left.symm))
      (h₁.trans (hx'.right.trans hy'.right.symm)) hm hi)
  by_contra! he
  obtain ⟨z,hz₀,hz₁,hm,hi,hleft,hmid,hright,hcost⟩ :=
    ox.splice_path hab hb B (d-c) hy'.left hy'.right hy'.mem hy'.inc
  let n := a+(d-c)+(j-b)
  have hz : Route S l r z n := ⟨hz₀.trans hx.left,hz₁.trans hx.right,hm,hi⟩
  have hdrop : pathCost (fee W id v) B 0 (d-c) <
      pathCost (fee W id v) A 0 (b-a) + γ := by
    rw [fee_path_price W id v B,fee_path_price W id v A]
    linarith only [hopt,he,
      mul_le_mul_of_nonneg_left (le_abs_self v) (Nat.cast_nonneg (α:=ℝ) (d-c)),
      mul_le_mul_of_nonneg_left (neg_le_abs v) (Nat.cast_nonneg (α:=ℝ) (b-a))]
  have heq := pathCost_shift (fee W id v) (x:=A) (y:=x) (a:=0) (b:=a) (m:=b-a)
    (fun i _ => by simp [A])
  rw [zero_add,Nat.add_sub_of_le hab] at heq
  have hnear : pathCost (fee W id v) z 0 n < pathCost (fee W id v) x 0 j + γ := by
    unfold n
    rw [hcost,← pathCost_add _ x (Nat.zero_le b) hb,← pathCost_add _ x (Nat.zero_le a) hab]
    linarith only [hdrop,heq]
  have hmin ⦃w k⦄ (hw : Route S l r w k) :=
    ox.best _ _ (hw.left.trans hx.left.symm) (hw.right.trans hx.right.symm) hw.mem hw.inc
  have hv ⦃w k⦄ (hw : Route S l r w k) := (hmin hw).trans (le_add_of_nonneg_right hg.le)
  have hv' ⦃w k⦄ (hw : Route S l r w k) := hnear.le.trans (add_le_add_left (hmin hw) γ)
  have hjn : j ≤ n := by
    refine hc.nested hs hx hz hv hv' hb h₁ ?_
    intro i hi he
    rcases he with hi'|hi'
    · exact ⟨i,by unfold n; omega,hleft i hi'⟩
    exact ⟨a+(d-c)+(i-b),by unfold n; omega,
      (hright (i-b) (by omega)).trans (by rw [Nat.add_sub_of_le hi'])⟩
  have hnj : n ≤ j := by
    refine hc.nested hs hz hx hv' hv (by unfold n; omega : a+(d-c) ≤ n) (h₂.shift hmid) ?_
    intro i hi he
    unfold n at hi
    rcases he with hi'|hi'
    · exact ⟨i,by omega,(hleft i hi').symm⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi'
    exact ⟨b+k,by omega,(hright k (by omega)).symm⟩
  have hlen : b-a = d-c := by unfold n at hjn hnj; omega
  have hle := (ox.restrict hab hb).best B (d-c) hy'.left
    (hy'.right.trans hx'.right.symm) hy'.mem hy'.inc
  change pathCost (fee W id v) A 0 (b-a) ≤ pathCost (fee W id v) B 0 (d-c) at hle
  rw [fee_path_price W id v A,fee_path_price W id v B,hlen] at hle
  rw [hlen] at hopt
  exact hopt.not_ge (le_of_add_le_add_right hle)

end OracleCount.GridCone
