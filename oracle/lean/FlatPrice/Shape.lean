import PrunedTree.Steps

/-! # The shapes of binary trees

A tree of cuts below a dyadic interval is given by its shape. `shapes d` are the shapes of depth at most d.
`sum_weights`: the sum over all shapes of 2 to the number of leaves times ε to the number of cuts is at most 4, if
ε ≤ 1/8. So the number of trees with D cuts does not matter. `orth`: the squared errors of the Haar coefficients of a tree
are at most the squared errors of the heights on its leaves. -/

open Set Finset
noncomputable section
namespace OracleCount.PrunedTree.Flat

/-- The shape of a tree of cuts: nothing is cut, or the interval is cut and the halves have their own shapes. -/
inductive Shape where
  | leaf : Shape
  | node (l r : Shape) : Shape

open Classical in
/-- The shapes of depth at most d. -/
def shapes : ℕ → Finset Shape
  | 0 => {.leaf}
  | d+1 => insert .leaf ((shapes d ×ˢ shapes d).image fun p => .node p.1 p.2)

namespace Shape

/-- The sum of g over the intervals that are cut, if the tree starts at i. -/
def sum (g : ℕ × ℕ → ℝ) : Shape → ℕ × ℕ → ℝ
  | leaf, _ => 0
  | node l r, i => g i + (l.sum g (low i) + r.sum g (high i))

/-- The number of cuts. -/
def size : Shape → ℕ
  | leaf => 0
  | node l r => l.size + r.size + 1

/-- All intervals that are cut have the property P. -/
def All (P : ℕ × ℕ → Prop) : Shape → ℕ × ℕ → Prop
  | leaf, _ => True
  | node l r, i => P i ∧ l.All P (low i) ∧ r.All P (high i)

/-- The leaves, if the tree starts at i. -/
def ends : Shape → ℕ × ℕ → Finset (ℕ × ℕ)
  | leaf, i => {i}
  | node l r, i => l.ends (low i) ∪ r.ends (high i)

/-- The weight in the sum over all shapes. -/
def weight (ε : ℝ) (t : Shape) : ℝ := 2^(t.size+1) * ε^t.size

end Shape
open Shape

theorem leaf_mem (d : ℕ) : Shape.leaf ∈ shapes d := by cases d <;> simp [shapes]

theorem node_mem {d : ℕ} {l r : Shape} (hl : l ∈ shapes d) (hr : r ∈ shapes d) : Shape.node l r ∈ shapes (d+1) := by
  simp [shapes, hl, hr]

theorem weight_node (ε : ℝ) (l r : Shape) : (Shape.node l r).weight ε = ε * (l.weight ε * r.weight ε) := by
  simp only [weight, size]; ring

theorem weight_nonneg {ε : ℝ} (h : 0 ≤ ε) (t : Shape) : 0 ≤ t.weight ε := by unfold weight; positivity

/-- **The sum over all trees.** -/
theorem sum_weights {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/8) (d : ℕ) : ∑ t ∈ shapes d, t.weight ε ≤ 4 := by
  classical
  induction d with
  | zero => simp [shapes, weight, size]; norm_num
  | succ d ih =>
    have hS : 0 ≤ ∑ t ∈ shapes d, t.weight ε := sum_nonneg fun t _ => weight_nonneg h0 t
    have e : ∑ t ∈ (shapes d ×ˢ shapes d).image (fun p => Shape.node p.1 p.2), t.weight ε =
        ε * ((∑ t ∈ shapes d, t.weight ε) * ∑ t ∈ shapes d, t.weight ε) := by
      rw [sum_image fun p _ q _ h => by
        simp only [Shape.node.injEq] at h; exact Prod.ext h.1 h.2]
      simp only [weight_node]
      rw [← mul_sum, sum_product, sum_mul_sum]
    rw [shapes, sum_insert (by simp), e]
    have h2 : (Shape.leaf).weight ε = 2 := by simp [weight, size]
    rw [h2]
    nlinarith [mul_le_mul ih ih hS (by norm_num)]

namespace Shape
variable {P : ℕ × ℕ → Prop} {t : Shape} {i q : ℕ × ℕ}

theorem sum_mono {g h : ℕ × ℕ → ℝ} (hP : t.All P i) (hg : ∀ j, P j → g j ≤ h j) : t.sum g i ≤ t.sum h i := by
  induction t generalizing i with
  | leaf => exact le_rfl
  | node l r hl hr => exact add_le_add (hg i hP.1) (add_le_add (hl hP.2.1) (hr hP.2.2))

theorem sum_add (g h : ℕ × ℕ → ℝ) (a b : ℝ) : t.sum (fun j => a * g j + b * h j) i = a * t.sum g i + b * t.sum h i := by
  induction t generalizing i with
  | leaf => simp [sum]
  | node l r hl hr => simp only [sum, hl, hr]; ring

theorem sum_const (c : ℝ) : t.sum (fun _ => c) i = t.size * c := by
  induction t generalizing i with
  | leaf => simp [sum, size]
  | node l r hl hr => simp only [sum, size, hl, hr]; push_cast; ring

theorem ends_card (t : Shape) (i : ℕ × ℕ) : (t.ends i).card ≤ t.size + 1 := by
  induction t generalizing i with
  | leaf => simp [ends, size]
  | node l r hl hr =>
    refine (Finset.card_union_le _ _).trans ?_
    have := hl (low i); have := hr (high i)
    simp only [size]; omega

/-- The half-open interval. -/
def _root_.OracleCount.PrunedTree.Flat.box (i : ℕ × ℕ) : Set ℝ := Ico (bin i).1 (bin i).2

theorem _root_.OracleCount.PrunedTree.Flat.box_low (i : ℕ × ℕ) : box (low i) ⊆ box i := by
  intro x hx
  have h1 : (bin (low i)).1 ≤ x ∧ x < (bin (low i)).2 := hx
  have h2 := bin_lt (high i)
  rw [low_fst, low_snd] at h1
  rw [high_snd] at h2
  exact ⟨h1.1, h1.2.trans h2⟩

theorem _root_.OracleCount.PrunedTree.Flat.box_high (i : ℕ × ℕ) : box (high i) ⊆ box i := by
  intro x hx
  have h1 : (bin (high i)).1 ≤ x ∧ x < (bin (high i)).2 := hx
  have h2 := bin_lt (low i)
  rw [low_fst, low_snd] at h2
  rw [high_snd] at h1
  exact ⟨h2.le.trans h1.1, h1.2⟩

theorem _root_.OracleCount.PrunedTree.Flat.box_disj (i : ℕ × ℕ) : Disjoint (box (low i)) (box (high i)) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have h3 : x < (bin (low i)).2 := h1.2
  rw [low_snd] at h3
  exact h3.not_ge h2.1

theorem ends_sub (h : q ∈ t.ends i) : box q ⊆ box i := by
  induction t generalizing i with
  | leaf => rw [mem_singleton.mp h]
  | node l r hl hr =>
    rcases mem_union.mp h with h | h
    · exact (hl h).trans (box_low i)
    · exact (hr h).trans (box_high i)

theorem ends_inside (hi : Inside i) (h : q ∈ t.ends i) : Inside q := by
  induction t generalizing i with
  | leaf => rwa [mem_singleton.mp h]
  | node l r hl hr =>
    rcases mem_union.mp h with h | h
    · exact hl hi.low h
    · exact hr hi.high h

theorem ends_disjoint (t : Shape) (i : ℕ × ℕ) : (t.ends i : Set (ℕ × ℕ)).PairwiseDisjoint box := by
  induction t generalizing i with
  | leaf => simp [ends]
  | node l r hl hr =>
    rw [ends, coe_union]
    refine (pairwiseDisjoint_union).mpr ⟨hl _, hr _, fun a ha b hb _ => ?_⟩
    exact (box_disj i).mono (ends_sub ha) (ends_sub hb)

theorem ends_apart (l r : Shape) (i : ℕ × ℕ) : Disjoint (l.ends (low i)) (r.ends (high i)) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  have h : (bin q).1 ∈ box q := ⟨le_rfl, bin_lt q⟩
  exact Set.disjoint_left.mp (box_disj i) (ends_sub h1 h) (ends_sub h2 h)

/-- The errors of the heights on the leaves. -/
theorem orth {m : ℕ × ℕ → ℝ} (hm : Adds m) (hi : Inside i) :
    t.sum (fun j => haar m j ^ 2) i + 2^i.1 * m i ^ 2 = ∑ q ∈ t.ends i, 2^q.1 * m q ^ 2 := by
  induction t generalizing i with
  | leaf => simp [sum, ends]
  | node l r hl hr =>
    rw [ends, sum_union (ends_apart l r i), ← hl hi.low, ← hr hi.high, sum, hm i hi, haar, mul_pow,
      Real.sq_sqrt (by positivity)]
    have a : (low i).1 = i.1+1 := rfl
    have b : (high i).1 = i.1+1 := rfl
    rw [a, b, pow_succ]; ring

/-- The interval of which q is a half. -/
def _root_.OracleCount.PrunedTree.Flat.up (q : ℕ × ℕ) : ℕ × ℕ := (q.1-1, q.2/2)

theorem _root_.OracleCount.PrunedTree.Flat.up_low (i : ℕ × ℕ) : up (low i) = i := by
  obtain ⟨a, b⟩ := i; simp [up, low]

theorem _root_.OracleCount.PrunedTree.Flat.up_high (i : ℕ × ℕ) : up (high i) = i := by
  obtain ⟨a, b⟩ := i; simp only [up, high, Prod.mk.injEq]; omega

/-- Each leaf is a half of an interval that is cut. -/
theorem ends_up (hP : t.All P i) (ht : t ≠ .leaf) (h : q ∈ t.ends i) : P (up q) ∧ (q = low (up q) ∨ q = high (up q)) := by
  induction t generalizing i with
  | leaf => exact absurd rfl ht
  | node l r hl hr =>
    rcases mem_union.mp h with h | h
    · by_cases h0 : l = .leaf
      · subst h0
        rw [mem_singleton.mp h, up_low]; exact ⟨hP.1, Or.inl rfl⟩
      · exact hl hP.2.1 h0 h
    · by_cases h0 : r = .leaf
      · subst h0
        rw [mem_singleton.mp h, up_high]; exact ⟨hP.1, Or.inr rfl⟩
      · exact hr hP.2.2 h0 h

end Shape
end OracleCount.PrunedTree.Flat
