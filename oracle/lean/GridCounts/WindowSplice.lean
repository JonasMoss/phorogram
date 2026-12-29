module
public import GridCounts.ConeForce
import Mathlib.Tactic

/-! # Replacing an optimal segment by any tied optimum

For oracle/notes/ratio-one-general.md, §3, Corollary 3. The paths can
have different numbers of knots. The replacement keeps the original
endpoints and every knot outside the closed replacement interval.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x y : ℕ → ℝ} {n m i j : ℕ}

theorem BestPath.replace_between (hx : BestPath S F x n) (hy : BestPath S F y m)
    (hij : i ≤ j) (hjn : j ≤ n) (h₀ : y 0 = x i) (h₁ : y m = x j) :
    ∃ z : ℕ → ℝ, z 0 = x 0 ∧ z (i+m+(n-j)) = x n ∧ BestPath S F z (i+m+(n-j)) ∧
      pathCost F z 0 (i+m+(n-j)) = pathCost F x 0 n ∧
      z '' Iic (i+m+(n-j)) = ((x '' Iic n) \ Icc (x i) (x j)) ∪ (y '' Iic m) := by
  have he : pathCost F y 0 m = pathCost F x i j := by
    refine le_antisymm ?_ (hx.segment hij hjn y m h₀ h₁ hy.mem hy.inc)
    have hs := hx.restrict hij hjn
    have h := hy.best _ _ (by simpa using h₀.symm)
      (by simpa only [Nat.add_sub_of_le hij] using h₁.symm) hs.mem hs.inc
    have eq := pathCost_shift F (x := fun k => x (i+k)) (y := x) (a := 0)
      (b := i) (m := j-i) (fun k _ => by simp)
    rw [zero_add,Nat.add_sub_of_le hij] at eq
    exact h.trans_eq eq
  obtain ⟨z,hz₀,hz₁,hm,hi,left,mid,right,hcost⟩ :=
    hx.splice_path hij hjn y m h₀ h₁ hy.mem hy.inc
  rw [he,pathCost_add F x (Nat.zero_le i) hij,pathCost_add F x (Nat.zero_le j) hjn] at hcost
  refine ⟨z,hz₀,hz₁,⟨hm,hi,?_⟩,hcost,?_⟩
  · intro w k hw₀ hw₁ hw hi'
    exact hcost.trans_le (hx.best w k (hw₀.trans hz₀) (hw₁.trans hz₁) hw hi')
  ext t
  constructor
  · rintro ⟨k,hk,rfl⟩
    change k ≤ i+m+(n-j) at hk
    rcases lt_or_ge k i with h|h
    · rw [left k h.le]
      exact Or.inl ⟨⟨k,by change k ≤ n; omega,rfl⟩,fun e => (hx.mono h (hij.trans hjn)).not_ge e.1⟩
    by_cases hk' : k ≤ i+m
    · right
      exact ⟨k-i,by change k-i ≤ m; omega,by rw [← mid _ (by omega),Nat.add_sub_of_le h]⟩
    let d := k-(i+m)
    have hd : d ≤ n-j := by unfold d; omega
    have hk' : i+m+d = k := by unfold d; omega
    rw [← hk',right d hd]
    exact Or.inl ⟨⟨j+d,show j+d ≤ n by omega,rfl⟩,fun e =>
      (hx.mono (show j < j+d by omega) (by omega)).not_ge e.2⟩
  · rintro (⟨⟨k,hk,rfl⟩,hout⟩|⟨k,hk,rfl⟩)
    · change k ≤ n at hk
      by_cases hl : k ≤ i
      · exact ⟨k,show k ≤ i+m+(n-j) by omega,left k hl⟩
      have hr : j < k := by
        by_contra! h
        exact hout ⟨(hx.mono (by omega) hk).le,(h.eq_or_lt.elim
          (fun he => by rw [he]) (fun he => (hx.mono he hjn).le))⟩
      exact ⟨i+m+(k-j),show i+m+(k-j) ≤ i+m+(n-j) by omega,by
        rw [right _ (by omega),Nat.add_sub_of_le hr.le]⟩
    · change k ≤ m at hk
      exact ⟨i+k,show i+k ≤ i+m+(n-j) by omega,mid k hk⟩

end OracleCount.GridCone
