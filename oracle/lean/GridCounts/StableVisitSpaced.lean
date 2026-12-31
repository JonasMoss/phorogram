module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # Filling the gaps between selected blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Add every P-th start outside the selected blocks. Inside each selected
block retain just the two extremes, whose index gap is at most P.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_spaced {S : Set ℝ} {x : ℕ → ℝ} {L D K : ℝ} {j P : ℕ} {I : Finset ℕ}
    (hx : Route S 0 L x j) (hD : 0 < D) (hP : 0 < P) (hk : K ≤ (P:ℝ))
    (hc : ∀ i ∈ I, (visitStarts D 1 0 x j i).Nonempty ∧ visitLoad D 1 0 x j i ≤ K) :
    ∃ U : Finset ℕ, 0 ∈ U ∧ j ∈ U ∧ U ⊆ range (j+1) ∧ U.card ≤ 2*I.card + j/P + 2 ∧
      (∀ i ∈ I, visitFirst D 1 0 x j i ∈ U ∧ visitLast D 1 0 x j i ∈ U) ∧
      (∀ n ∈ U, n < j → ∀ i ∈ I, visitBlock D 1 0 (x n) = i →
        n = visitFirst D 1 0 x j i ∨ n = visitLast D 1 0 x j i) ∧
      ∀ a ∈ U, ∀ b ∈ U, a < b → (∀ n ∈ U, a < n → n < b → False) → b ≤ a+P := by
  let l := visitFirst D 1 0 x j
  let r := visitLast D 1 0 x j
  let f (a : ℕ) := (a+1)*P
  let M := ((range (j/P)).image f).filter fun n => visitBlock D 1 0 (x n) ∉ I
  let U := insert 0 (insert j (I.image l ∪ I.image r ∪ M))
  have hf (i) (hi : i ∈ I) :
      l i ∈ visitStarts D 1 0 x j i ∧ r i ∈ visitStarts D 1 0 x j i := by
    obtain ⟨n,hn⟩ := (hc i hi).1
    exact ⟨(visitStarts.bounds hn).1,(visitStarts.bounds hn).2.1⟩
  have hu (i) (hi : i ∈ I) : l i ∈ U ∧ r i ∈ U := by
    simp only [U,mem_insert,mem_union]
    exact ⟨.inr (.inr (.inl (.inl (mem_image_of_mem _ hi)))),
      .inr (.inr (.inl (.inr (mem_image_of_mem _ hi))))⟩
  have hs : U ⊆ range (j+1) := by
    intro n hn
    simp only [U,mem_insert,mem_union] at hn
    apply mem_range.mpr
    rcases hn with rfl|rfl|((hn|hn)|hn)
    · exact Nat.zero_lt_succ _
    · exact Nat.lt_succ_self _
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact Nat.lt_succ_of_lt (mem_range.mp (mem_filter.mp (hf i hi).1).1)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact Nat.lt_succ_of_lt (mem_range.mp (mem_filter.mp (hf i hi).2).1)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hn).1
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hP).mp (mem_range.mp ha))
  refine ⟨U,mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),hs,?_,hu,?_,?_⟩
  · have hm : M.card ≤ j/P :=
      (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)
    have hi : (I.image l ∪ I.image r).card ≤ I.card + I.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have he := (card_union_le _ _).trans (Nat.add_le_add hi hm)
    unfold U
    have := card_insert_le 0 (insert j (I.image l ∪ I.image r ∪ M))
    have hh := card_insert_le j (I.image l ∪ I.image r ∪ M)
    omega
  · intro n hn hj i hi he
    simp only [U,mem_insert,mem_union] at hn
    rcases hn with rfl|rfl|((hn|hn)|hn)
    · have hv : 0 ∈ visitStarts D 1 0 x j i := mem_filter.mpr ⟨mem_range.mpr hj,he⟩
      exact .inl (Nat.eq_zero_of_le_zero (visitStarts.bounds hv).2.2.1).symm
    · exact (lt_irrefl _ hj).elim
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
      exact .inl (congrArg l ((mem_filter.mp (hf q hq).1).2.symm.trans he))
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
      exact .inr (congrArg r ((mem_filter.mp (hf q hq).2).2.symm.trans he))
    exact ((mem_filter.mp hn).2 (he.symm ▸ hi)).elim
  intro a _ b hb _ hgap
  by_contra! hab
  let n := f (a/P)
  have h₁ : a < n ∧ n ≤ a+P := by
    unfold n f
    rw [Nat.add_mul,one_mul]
    have h := Nat.mod_add_div a P
    rw [Nat.mul_comm P] at h
    have := Nat.mod_lt a hP
    omega
  have h₂ := h₁.2.trans_lt hab
  have hj := h₂.trans_le (Nat.le_of_lt_succ (mem_range.mp (hs hb)))
  let i := visitBlock D 1 0 (x n)
  by_cases hi : i ∈ I
  · have hv : n ∈ visitStarts D 1 0 x j i := mem_filter.mpr ⟨mem_range.mpr hj,rfl⟩
    obtain ⟨hl,hr,hl',hr'⟩ := visitStarts.bounds hv
    have ha : l i ≤ a := le_of_not_gt fun h => hgap _ (hu i hi).1 h (hl'.trans_lt h₂)
    have hb' : b ≤ r i := le_of_not_gt fun h => hgap _ (hu i hi).2 (h₁.1.trans_le hr') h
    have ht : visitSpan D 1 0 i x j (l i) (r i) :=
      ⟨ha.trans_lt (h₁.1.trans_le hr'),mem_range.mp (mem_filter.mp hr).1,
        (mem_filter.mp hl).2,(mem_filter.mp hr).2⟩
    have hp : r i-l i ≤ P :=
      Nat.cast_le.mp ((hx.visit_span hD one_pos ht).2.trans ((hc i hi).2.trans hk))
    omega
  have hm : n ∈ M := mem_filter.mpr ⟨mem_image.mpr
    ⟨a/P,mem_range.mpr ((Nat.le_div_iff_mul_le hP).mpr hj.le),rfl⟩,hi⟩
  exact hgap n (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hm))) h₁.1 h₂

end OracleCount.GridCone
