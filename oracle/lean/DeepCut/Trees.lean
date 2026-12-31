import RandomCuts.Bump
import Count.Grid
import Mathlib.Tactic

/-! # Prunings of trees that are deep inside given blocks

The blocks have the ends b 0 < b 1 < …. The tree cuts block i at c i, its left part at u i and its right part
at v i. Below these four pieces it may use any cuts. -/
open Finset
noncomputable section
namespace DeepCut
open OracleCount OracleCount.RandomCuts

/-- P is a set of adjacent bins that fill (l,r). -/
inductive Cells : ℝ → ℝ → Bins → Prop
  | one {l r : ℝ} (h : l < r) : Cells l r {(l,r)}
  | join {l m r : ℝ} {A B : Bins} (h1 : Cells l m A) (h2 : Cells m r B) : Cells l r (A ∪ B)

/-- The part (l,r) of a block stays whole, or it keeps its cut u and any cuts below. -/
def Part (l r u : ℝ) (P : Bins) : Prop :=
  P = {(l,r)} ∨ ∃ A B, Cells l u A ∧ Cells u r B ∧ P = A ∪ B

/-- P is a pruning of the blocks i, …, j-1. If `joined` is false, blocks are never joined. -/
inductive Deep (joined : Prop) (b c u v : ℕ → ℝ) : ℕ → ℕ → Bins → Prop
  | whole {i j : ℕ} (h : i < j) (hj : joined ∨ j = i+1) : Deep joined b c u v i j {(b i, b j)}
  | cut (i : ℕ) {A B : Bins} (h1 : Part (b i) (c i) (u i) A) (h2 : Part (c i) (b (i+1)) (v i) B) :
      Deep joined b c u v i (i+1) (A ∪ B)
  | next {i j k : ℕ} {A B : Bins} (h1 : Deep joined b c u v i j A) (h2 : Deep joined b c u v j k B) :
      Deep joined b c u v i k (A ∪ B)

/-- All bins of A lie in (l,r). -/
def Inside (l r : ℝ) (A : Bins) : Prop := ∀ e ∈ A, l ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ r

variable {l m r x : ℝ} {A B P : Bins}

theorem Inside.union (h1 : Inside l m A) (h2 : Inside m r B) (a : l ≤ m) (b : m ≤ r) : Inside l r (A ∪ B) := by
  intro e he
  rcases mem_union.1 he with he | he
  · obtain ⟨x, y, z⟩ := h1 e he; exact ⟨x, y, z.trans b⟩
  · obtain ⟨x, y, z⟩ := h2 e he; exact ⟨a.trans x, y, z⟩

theorem Inside.sum (h1 : Inside l m A) (h2 : Inside m r B) (K : ℝ × ℝ → ℝ) :
    ∑ e ∈ A ∪ B, K e = ∑ e ∈ A, K e + ∑ e ∈ B, K e :=
  sum_union (disjoint_left.2 fun e he he' => by
    have := h1 e he; have := h2 e he'; linarith)

theorem Cells.lt (h : Cells l r P) : l < r := by
  induction h with
  | one h => exact h
  | join _ _ h1 h2 => exact h1.trans h2

theorem Cells.inside (h : Cells l r P) : Inside l r P := by
  induction h with
  | one h => intro e he; rw [mem_singleton.1 he]; exact ⟨le_rfl, h, le_rfl⟩
  | join a b h1 h2 => exact h1.union h2 a.lt.le b.lt.le

theorem Part.inside (h : Part l r x P) (hlr : l < r) : Inside l r P := by
  rcases h with rfl | ⟨A, B, a, b, rfl⟩
  · intro e he; rw [mem_singleton.1 he]; exact ⟨le_rfl, hlr, le_rfl⟩
  · exact a.inside.union b.inside a.lt.le b.lt.le

/-- The squared noise of a bin for the errors w. -/
def pull (w : ℝ → ℝ) (e : ℝ × ℝ) : ℝ := (w e.2 - w e.1)^2/(e.2-e.1)

/-- Cuts only add noise. -/
theorem Cells.pull_le {w : ℝ → ℝ} (h : Cells l r P) : pull w (l,r) ≤ ∑ e ∈ P, pull w e := by
  induction h with
  | one h => simp
  | @join l m r A B a b h1 h2 =>
    rw [a.inside.sum b.inside]
    have := bump_nonneg (w := w) a.lt b.lt
    unfold bump at this
    unfold pull at *
    simp only at *
    linarith

variable {K β : ℝ × ℝ → ℝ} {w : ℝ → ℝ}

/-- A part pays its noise, and its bias or the noise of its cut. -/
theorem Part.pays (h : Part l r x P) (hβ : ∀ e : ℝ × ℝ, e.1 < e.2 → 0 ≤ β e) (hK : ∀ e : ℝ × ℝ, e.1 < e.2 → K e = β e + pull w e)
    (hlr : l < r) : pull w (l,r) + min (β (l,r)) (bump w l r x) ≤ ∑ e ∈ P, K e := by
  rcases h with rfl | ⟨A, B, a, b, rfl⟩
  · rw [sum_singleton, hK _ hlr]; linarith [min_le_left (β (l,r)) (bump w l r x)]
  · have low {l r : ℝ} {A : Bins} (h : Cells l r A) : pull w (l,r) ≤ ∑ e ∈ A, K e :=
      h.pull_le.trans (sum_le_sum fun e he => by
        have := (h.inside e he).2.1
        rw [hK e this]; linarith [hβ e this])
    rw [a.inside.sum b.inside]
    have e : bump w l r x = pull w (l,x) + pull w (x,r) - pull w (l,r) := rfl
    linarith [min_le_right (β (l,r)) (bump w l r x), low a, low b]

/-- What a block pays if it keeps its first cut. -/
def least (β : ℝ × ℝ → ℝ) (w : ℝ → ℝ) (l r c u v : ℝ) : ℝ :=
  pull w (l,r) + bump w l r c + min (β (l,c)) (bump w l c u) + min (β (c,r)) (bump w c r v)

variable {joined : Prop} {b c u v : ℕ → ℝ} {k i j : ℕ}

theorem Deep.lt (h : Deep joined b c u v i j P) : i < j := by
  induction h with
  | whole h _ => exact h
  | cut i _ _ => exact Nat.lt_succ_self i
  | next _ _ h1 h2 => exact h1.trans h2

theorem Deep.inside (hb : ∀ i < k, b i < c i ∧ c i < b (i+1)) (hm : ∀ i j, i < j → j ≤ k → b i < b j)
    (h : Deep joined b c u v i j P) (hj : j ≤ k) : Inside (b i) (b j) P := by
  induction h with
  | whole h _ => intro e he; rw [mem_singleton.1 he]; exact ⟨le_rfl, hm _ _ h hj, le_rfl⟩
  | cut i h1 h2 =>
    obtain ⟨x, y⟩ := hb i (by omega)
    exact (h1.inside x).union (h2.inside y) x.le y.le
  | next a b h1 h2 =>
    have := a.lt; have := b.lt
    exact (h1 (by omega)).union (h2 hj) (hm _ _ a.lt (by omega)).le (hm _ _ b.lt hj).le

/-- **Charges add up.** -/
theorem Deep.charge (hb : ∀ i < k, b i < c i ∧ c i < b (i+1)) (hm : ∀ i j, i < j → j ≤ k → b i < b j)
    (hβ : ∀ e : ℝ × ℝ, e.1 < e.2 → 0 ≤ β e) (hK : ∀ e : ℝ × ℝ, e.1 < e.2 → K e = β e + pull w e) {q : ℕ → ℝ}
    (h1 : ∀ i < k, q i ≤ K (b i, b (i+1))) (h2 : ∀ i < k, q i ≤ least β w (b i) (b (i+1)) (c i) (u i) (v i))
    (h3 : joined → ∀ i j, i+2 ≤ j → j ≤ k → ∑ l ∈ Ico i j, q l ≤ K (b i, b j))
    (h : Deep joined b c u v i j P) (hj : j ≤ k) : ∑ l ∈ Ico i j, q l ≤ ∑ e ∈ P, K e := by
  induction h with
  | @whole i j h h' =>
    rw [sum_singleton]
    rcases (show j = i+1 ∨ i+2 ≤ j by omega) with rfl | h2'
    · rw [Nat.Ico_succ_singleton, sum_singleton]; exact h1 i (by omega)
    · exact h3 (h'.resolve_right (by omega)) i j h2' hj
  | cut i a a' =>
    obtain ⟨x, y⟩ := hb i (by omega)
    rw [Nat.Ico_succ_singleton, sum_singleton, (a.inside x).sum (a'.inside y)]
    refine (h2 i (by omega)).trans ?_
    have p1 := a.pays hβ hK x
    have p2 := a'.pays hβ hK y
    unfold least
    have e : bump w (b i) (b (i+1)) (c i) = pull w (b i, c i) + pull w (c i, b (i+1)) - pull w (b i, b (i+1)) := rfl
    rw [e]; linarith
  | next a b hl hr =>
    have a1 := a.lt
    have a2 := b.lt
    rw [(a.inside hb hm (by omega)).sum (b.inside hb hm hj), ← sum_Ico_consecutive q a1.le a2.le]
    exact add_le_add (hl (by omega)) (hr hj)
end DeepCut
