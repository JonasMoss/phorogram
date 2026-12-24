module

public import HaarRisk.DictBase
import Mathlib.Tactic

/-! First-crossing frontiers and the total width of bins that straddle
a breakpoint of a piecewise approximation. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

theorem truncate_frontier {γ η l r : ℝ} {T : Tree} (hη : 0 < η) (hw : η*γ ≤ r-l)
    (hv : T.Valid η l r) (ht : ∀ e ∈ T.bins l r, e.2-e.1 ≤ γ) :
    ∃ V : Tree, Prunes V T ∧ ∀ e ∈ V.bins l r, η*γ ≤ e.2-e.1 ∧ e.2-e.1 ≤ γ := by
  induction T generalizing l r with
  | leaf =>
    have h : r-l ≤ γ := ht (l,r) (by simp [Tree.bins])
    exact ⟨.leaf,.stop _,by simpa [Tree.bins] using And.intro hw h⟩
  | split t L R ih jh =>
    by_cases h : r-l ≤ γ
    · exact ⟨.leaf,.stop _,by simpa [Tree.bins] using And.intro hw h⟩
    rw [Tree.Valid] at hv
    rw [Tree.bins] at ht
    obtain ⟨_,_,hl,hr,hL,hR⟩ := hv
    have h' := mul_le_mul_of_nonneg_left (le_of_not_ge h) hη.le
    obtain ⟨A,hA,ha⟩ := ih (h'.trans hl) hL (fun e he => ht e (Finset.mem_union_left _ he))
    obtain ⟨B,hB,hb⟩ := jh (h'.trans hr) hR (fun e he => ht e (Finset.mem_union_right _ he))
    refine ⟨.split t A B,.keep t hA hB,fun e he => ?_⟩
    rw [Tree.bins] at he
    exact (Finset.mem_union.mp he).elim (ha e) (hb e)

/-- Each straddling cell can be assigned a distinct breakpoint. A point
on a cell boundary does not count against either adjacent cell. -/
theorem bad_width {P : Bins} (hp : FreePartition P) (B : Finset ℝ) {γ : ℝ}
    (hg : 0 ≤ γ) (hw : ∀ e ∈ P, e.2-e.1 ≤ γ) :
    ∑ e ∈ P.filter (fun e => ∃ x ∈ B, e.1<x ∧ x<e.2), (e.2-e.1) ≤ B.card*γ := by
  let S := P.filter (fun e => ∃ x ∈ B, e.1<x ∧ x<e.2)
  have mem (e) (he : e ∈ S) : e ∈ P := (Finset.mem_filter.mp he).1
  have inside (e) (he : e ∈ S) : ∃ x ∈ B, e.1 < x ∧ x < e.2 := (Finset.mem_filter.mp he).2
  choose! x hx hl hr using inside
  have hc : S.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn x (fun e he => hx e he)
    intro e he f hf h
    rcases hp.sep _ (mem e he) _ (mem f hf) with h'|h'|h'
    · exact h'
    · linarith [hr e he,hl f hf]
    · linarith [hr f hf,hl e he]
  calc
    _ ≤ ∑ _e ∈ S, γ := Finset.sum_le_sum (fun e he => hw e (mem e he))
    _ = S.card*γ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hg

end OracleCount.HaarRisk
