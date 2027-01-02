module
public import GridCounts.StableVisitLayout
import Mathlib.Tactic

/-! # Reading the block layout from two sets of guards

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Take the first and last guards of each path in a chosen block. When
each path supplies exactly two, every site of the open overlap in the
block is available for exchange.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitBlockGuard {k : ℕ} (u b : ℝ) (N r : ℕ) (X : Finset (Fin k)) (i : ℕ) :=
  X.filter fun n => visitBlock b N r (visitTime u n) = i

variable {k : ℕ} [NeZero k]

def VisitLayout.of_guards (u b : ℝ) (N r : ℕ) (I : Finset ℕ) (X Y : Finset (Fin k))
    (hX : ∀ i ∈ I, (visitBlockGuard u b N r X i).Nonempty)
    (hY : ∀ i ∈ I, (visitBlockGuard u b N r Y i).Nonempty) : VisitLayout k where
  b := b
  N := N
  r := r
  blocks := I
  guard := X ∪ Y
  a i := if hi : i ∈ I then (visitBlockGuard u b N r X i).min' (hX i hi) else 0
  c i := if hi : i ∈ I then (visitBlockGuard u b N r X i).max' (hX i hi) else 0
  d i := if hi : i ∈ I then (visitBlockGuard u b N r Y i).min' (hY i hi) else 0
  e i := if hi : i ∈ I then (visitBlockGuard u b N r Y i).max' (hY i hi) else 0
  anchors := by
    intro i hi
    simp only [dite_eq_left hi]
    exact ⟨mem_union_left _ (mem_filter.mp (min'_mem _ (hX i hi))).1,
      mem_union_left _ (mem_filter.mp (max'_mem _ (hX i hi))).1,
      mem_union_right _ (mem_filter.mp (min'_mem _ (hY i hi))).1,
      mem_union_right _ (mem_filter.mp (max'_mem _ (hY i hi))).1⟩

omit [NeZero k] in
private theorem visit_guard_pair {Z : Finset (Fin k)} {a c : Fin k}
    (hz : Z.Nonempty) (he : Z = {a,c}) (ha : a < c) :
    Z.min' hz = a ∧ Z.max' hz = c := by
  subst Z
  rw [min'_pair,max'_pair,min_eq_left ha.le,max_eq_right ha.le]
  exact ⟨rfl,rfl⟩

variable {u b : ℝ} {N r i : ℕ} {I : Finset ℕ} {X Y : Finset (Fin k)}
    {a c d e n : Fin k}

theorem VisitLayout.of_guards_pair
    (hX : ∀ i ∈ I, (visitBlockGuard u b N r X i).Nonempty)
    (hY : ∀ i ∈ I, (visitBlockGuard u b N r Y i).Nonempty)
    (hi : i ∈ I) (hx : visitBlockGuard u b N r X i = {a,c})
    (hy : visitBlockGuard u b N r Y i = {d,e}) (ha : a < c) (hd : d < e) :
    let A := of_guards u b N r I X Y hX hY
    A.a i = a ∧ A.c i = c ∧ A.d i = d ∧ A.e i = e := by
  obtain ⟨h₁,h₂⟩ := visit_guard_pair (hX i hi) hx ha
  obtain ⟨h₃,h₄⟩ := visit_guard_pair (hY i hi) hy hd
  simp only [of_guards,dite_eq_left hi,h₁,h₂,h₃,h₄,and_self]

theorem VisitLayout.of_guards_group
    (hX : ∀ i ∈ I, (visitBlockGuard u b N r X i).Nonempty)
    (hY : ∀ i ∈ I, (visitBlockGuard u b N r Y i).Nonempty)
    (hi : i ∈ I) (hx : visitBlockGuard u b N r X i = {a,c})
    (hy : visitBlockGuard u b N r Y i = {d,e}) (ha : a < c) (hd : d < e)
    (hn : visitBlock b N r (visitTime u n) = i)
    (ho : visitTime u n ∈ Set.Ioo (visitTime u a) (visitTime u c) ∩
      Set.Ioo (visitTime u d) (visitTime u e)) :
    let A := of_guards u b N r I X Y hX hY
    n ∉ A.guard ∧ n ∈ A.group u ⟨i,hi⟩ := by
  intro A
  have outside (Z : Finset (Fin k)) (l r' : Fin k)
      (he : visitBlockGuard u b N r Z i = {l,r'})
      (ht : visitTime u n ∈ Set.Ioo (visitTime u l) (visitTime u r')) : n ∉ Z := by
    intro hm
    have hh : n ∈ visitBlockGuard u b N r Z i := mem_filter.mpr ⟨hm,hn⟩
    rw [he,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact lt_irrefl _ ht.1
    exact lt_irrefl _ ht.2
  have hz : n ∉ A.guard := fun hm =>
    (mem_union.mp hm).elim (outside X a c hx ho.1) (outside Y d e hy ho.2)
  have hi' : A.index u n = i := hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := of_guards_pair hX hY hi hx hy ha hd
  refine ⟨hz,⟨?_,hz,?_⟩,hi'⟩
  · rw [hi']
    exact hi
  rw [hi',overlap]
  rwa [h₁,h₂,h₃,h₄]

end OracleCount.GridCone
