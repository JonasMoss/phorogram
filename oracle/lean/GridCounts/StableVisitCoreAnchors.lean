module
public import GridCounts.StableVisitCore
import Mathlib.Tactic

/-! # The two extreme starts as guards of a nonempty core

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Away from the initial block, each extreme start has a positive grid
index. Filtering the union of the guards by block recovers each pair.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m k N r i : ℕ} {u b L U : ℝ} {I : Finset ℕ}

theorem Route.visit_core_span (hx : Route S L U x j)
    (hc : (visitCore b N r x j y m i).Nonempty) :
    visitSpan b N r i x j (visitFirst b N r x j i) (visitLast b N r x j i) := by
  obtain ⟨n,hn⟩ := hc
  obtain ⟨hm,⟨hl,hr⟩,_⟩ := mem_filter.mp hn
  obtain ⟨ha,hb,_,_⟩ := visitStarts.bounds hm
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  exact ⟨(hx.mono.lt_iff_lt (mem_range.mp ha).le (mem_range.mp hb).le).mp
    (hl.trans hr),mem_range.mp hb,ha',hb'⟩

theorem Route.visit_core_anchors (hx : Route (latticeSites 0 u) 0 (u*k) x j) (hu : 0 < u)
    (hc : ∀ i ∈ I, (visitCore b N r x j y m i).Nonempty)
    (h₀ : ∀ i ∈ I, visitBlock b N r 0 ≠ i) :
    ∃ X : Finset (Fin k), X.card ≤ 2*I.card ∧
      (∀ n ∈ X, visitBlock b N r (visitTime u n) ∈ I) ∧
      ∀ i ∈ I, ∃ a c : Fin k, visitBlockGuard u b N r X i = {a,c} ∧ a < c ∧
        x (visitFirst b N r x j i) = visitTime u a ∧
        x (visitLast b N r x j i) = visitTime u c := by
  have hs (i : ↥I) : ∃ a c : Fin k, visitBlock b N r (visitTime u a) = i.val ∧
      visitBlock b N r (visitTime u c) = i.val ∧ a < c ∧
      x (visitFirst b N r x j i) = visitTime u a ∧
      x (visitLast b N r x j i) = visitTime u c := by
    obtain ⟨hl,hr,ha,hc'⟩ := hx.visit_core_span (hc i i.property)
    have hp : 0 < visitFirst b N r x j i := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh,hx.left] at ha
      exact h₀ i i.property ha
    obtain ⟨a,_,he⟩ := (hx.visit_marks hu).2 _ (hl.trans hr).le hp
    obtain ⟨c,_,hf⟩ := (hx.visit_marks hu).2 _ hr.le (hp.trans hl)
    rw [he] at ha
    rw [hf] at hc'
    refine ⟨a,c,ha,hc',?_,he,hf⟩
    have h := hx.mono (hl.trans hr).le hr.le hl
    rw [he,hf,visitTime,visitTime] at h
    have hn : a.val+1 < c.val+1 := by exact_mod_cast (mul_lt_mul_iff_right₀ hu).mp h
    exact Fin.mk_lt_mk.mpr (Nat.lt_of_succ_lt_succ hn)
  choose a c h using hs
  let X := univ.image a ∪ univ.image c
  refine ⟨X,?_,?_,?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simp [two_mul]
  · intro n hn
    rcases mem_union.mp hn with hn|hn
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact (h i).1.symm ▸ i.property
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact (h i).2.1.symm ▸ i.property
  intro i hi
  let l : ↥I := ⟨i,hi⟩
  refine ⟨a l,c l,?_,(h l).2.2⟩
  ext n
  rw [visitBlockGuard,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hn,he⟩
    rcases mem_union.mp hn with hn|hn
    · obtain ⟨p,_,rfl⟩ := mem_image.mp hn
      exact Or.inl (congrArg a (Subtype.ext ((h p).1.symm.trans he)))
    obtain ⟨p,_,rfl⟩ := mem_image.mp hn
    exact Or.inr (congrArg c (Subtype.ext ((h p).2.1.symm.trans he)))
  rintro (rfl|rfl)
  · exact ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ l)),(h l).1⟩
  exact ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ l)),(h l).2.1⟩

end OracleCount.GridCone
