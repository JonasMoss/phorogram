import Count.Grid
import Mathlib.Tactic

/-! # Prunings of trees with a fixed frontier of blocks

The blocks have the ends b 0 < b 1 < …, and block i has one cut c i. A pruning keeps the cut of a
block, or removes it, or joins neighbouring blocks to one bin. -/

open Finset
noncomputable section
namespace MiddleCut
open OracleCount

/-- B is a set of bins that prune the blocks i, …, j-1. -/
inductive Pruned (b c : ℕ → ℝ) : ℕ → ℕ → Bins → Prop
  | keep (i : ℕ) : Pruned b c i (i+1) {(b i, c i), (c i, b (i+1))}
  | merge {i j : ℕ} (h : i < j) : Pruned b c i j {(b i, b j)}
  | join {i j k : ℕ} {B C : Bins} (l : Pruned b c i j B) (r : Pruned b c j k C) : Pruned b c i k (B ∪ C)

variable {b c : ℕ → ℝ} {k : ℕ}

theorem Pruned.lt {i j : ℕ} {B : Bins} (h : Pruned b c i j B) : i < j := by
  induction h with
  | keep i => exact Nat.lt_succ_self i
  | merge h => exact h
  | join _ _ h1 h2 => exact h1.trans h2

theorem ends_mono (hb : ∀ i < k, b i < c i ∧ c i < b (i+1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : b i ≤ b j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans ((hb j (by omega)).1.trans (hb j (by omega)).2).le

theorem ends_strict (hb : ∀ i < k, b i < c i ∧ c i < b (i+1)) {i j : ℕ} (hij : i < j) (hj : j ≤ k) : b i < b j :=
  ((hb i (by omega)).1.trans (hb i (by omega)).2).trans_le (ends_mono hb hij hj)

/-- All bins lie between the outer ends. -/
theorem Pruned.inside (hb : ∀ i < k, b i < c i ∧ c i < b (i+1)) {i j : ℕ} {B : Bins} (h : Pruned b c i j B)
    (hj : j ≤ k) : ∀ e ∈ B, b i ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ b j := by
  induction h with
  | keep i =>
    have := hb i (by omega)
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨le_rfl, this.1, this.2.le⟩
    · exact ⟨this.1.le, this.2, le_rfl⟩
  | merge h =>
    intro e he
    rw [mem_singleton] at he; subst he
    exact ⟨le_rfl, ends_strict hb h hj, le_rfl⟩
  | @join i j' k' B C l r h1 h2 =>
    intro e he
    have hr := r.lt
    have hl := l.lt
    rcases mem_union.mp he with he | he
    · obtain ⟨e1, e2, e3⟩ := h1 (by omega) e he
      exact ⟨e1, e2, e3.trans (ends_mono hb hr.le hj)⟩
    · obtain ⟨e1, e2, e3⟩ := h2 hj e he
      exact ⟨(ends_mono hb hl.le (by omega)).trans e1, e2, e3⟩

/-- **Charges add up.** Let q i be at most the cost of block i without its cut and with it. Let a bin of
two or more blocks cost at least their charges. Then every pruning costs at least all charges. -/
theorem Pruned.charge (hb : ∀ i < k, b i < c i ∧ c i < b (i+1)) {K : ℝ → ℝ → ℝ} {q : ℕ → ℝ}
    (h1 : ∀ i < k, q i ≤ K (b i) (b (i+1))) (h2 : ∀ i < k, q i ≤ K (b i) (c i) + K (c i) (b (i+1)))
    (h3 : ∀ i j, i+2 ≤ j → j ≤ k → ∑ l ∈ Ico i j, q l ≤ K (b i) (b j))
    {i j : ℕ} {B : Bins} (h : Pruned b c i j B) (hj : j ≤ k) :
    ∑ l ∈ Ico i j, q l ≤ ∑ e ∈ B, K e.1 e.2 := by
  induction h with
  | keep i =>
    have := hb i (by omega)
    rw [sum_pair (fun e => this.1.ne (congrArg Prod.fst e)), Nat.Ico_succ_singleton, sum_singleton]
    exact h2 i (by omega)
  | @merge i j h =>
    rw [sum_singleton]
    rcases (show j = i+1 ∨ i+2 ≤ j by omega) with rfl | h'
    · rw [Nat.Ico_succ_singleton, sum_singleton]; exact h1 i (by omega)
    · exact h3 i j h' hj
  | @join i j' k' B C l r hl hr =>
    have a1 := l.lt
    have a2 := r.lt
    have dis : Disjoint B C := disjoint_left.mpr fun e he he' => by
      have e1 := l.inside hb (by omega) e he
      have e2 := r.inside hb hj e he'
      linarith [e1.2.1, e1.2.2, e2.1]
    rw [sum_union dis, ← sum_Ico_consecutive q a1.le a2.le]
    exact add_le_add (hl (by omega)) (hr hj)

end MiddleCut
