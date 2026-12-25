module

public import FreeCuts.Interface

/-!
# Partitions as lists: replacing a middle part

Tools for the notched density (`oracle/notes/notched-density.md`). A partition with knots `p` and
`q` is `u ++ p :: (m ++ q :: v)`. The middle part `m` can be replaced by other knots.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts.Notch

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s u v m : List Knot}

/-- The order of two knots of a histogram. -/
abbrev Rel (p q : Knot) : Prop := p.1 < q.1 ∧ p.2 ≤ q.2

instance : IsTrans Knot Rel := ⟨fun _ _ _ h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩

theorem chain_iff : s.IsChain Rel ↔ s.Pairwise Rel := List.isChain_iff_pairwise

theorem pairwise (h : IsPartition X s) : s.Pairwise Rel := chain_iff.1 h.chain

/-- Two knots split a partition into three parts. -/
theorem exists_split (h : IsPartition X s) (hp : p ∈ s) (hq : q ∈ s) (hpq : p.1 < q.1) :
    ∃ u m v, s = u ++ p :: (m ++ q :: v) := by
  obtain ⟨u, w, rfl⟩ := List.append_of_mem hp
  have hw := List.pairwise_append.1 (pairwise h)
  simp only [List.mem_append, List.mem_cons] at hq
  rcases hq with hq | rfl | hq
  · exact absurd (hw.2.2 q hq p (by simp)).1 (not_lt.2 hpq.le)
  · exact absurd hpq (lt_irrefl _)
  · obtain ⟨m, v, rfl⟩ := List.append_of_mem hq
    exact ⟨u, m, v, rfl⟩

/-- The knots of the middle part lie strictly between, all others outside. -/
theorem places (h : IsPartition X (u ++ p :: (m ++ q :: v))) :
    p.1 < q.1 ∧ (∀ x ∈ u, x.1 < p.1) ∧ (∀ x ∈ m, p.1 < x.1 ∧ x.1 < q.1) ∧ ∀ x ∈ v, q.1 < x.1 := by
  have h0 := pairwise h
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at h0
  obtain ⟨-, ⟨h1, -, ⟨h2, -⟩, h3⟩, h4⟩ := h0
  exact ⟨(h1 q (by simp)).1, fun x hx => (h4 x hx p (by simp)).1,
    fun x hx => ⟨(h1 x (by simp [hx])).1, (h3 x hx q (by simp)).1⟩, fun x hx => (h2 x hx).1⟩

theorem middle_chain (h : IsPartition X (u ++ p :: (m ++ q :: v))) :
    (p :: (m ++ [q])).IsChain Rel := by
  rw [chain_iff]
  refine (pairwise h).sublist (List.Sublist.trans ?_ (List.sublist_append_right _ _))
  exact (List.Sublist.append_left (by simp) m).cons_cons p

/-- The middle part can be replaced by any other list of knots with admissible counts. -/
theorem replace {m' : List Knot} (h : IsPartition X (u ++ p :: (m ++ q :: v)))
    (hc : (p :: (m' ++ [q])).IsChain Rel)
    (hm : ∀ x ∈ m', below X x.1 ≤ x.2 ∧ x.2 ≤ upto X x.1) :
    IsPartition X (u ++ p :: (m' ++ q :: v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := pairwise h
    have h1 := chain_iff.1 hc
    change List.IsChain Rel _
    rw [chain_iff]
    have hpq : Rel p q := by
      simp only [List.pairwise_cons] at h1; exact h1.1 q (by simp)
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at h0 h1 ⊢
    obtain ⟨h2, ⟨h3, -, ⟨h4, h5⟩, -⟩, h6⟩ := h0
    refine ⟨h2, ⟨?_, h1.2.1, ⟨h4, h5⟩, ?_⟩, ?_⟩
    · rintro x (hx | rfl | hx)
      · exact h1.1 x (by simp [hx])
      · exact hpq
      · exact h3 x (by simp [hx])
    · rintro x hx y (rfl | hy)
      · exact h1.2.2.2 x hx y (by simp)
      · exact _root_.trans (h1.2.2.2 x hx q (by simp)) (h4 y hy)
    · rintro x hx y (rfl | hy | rfl | hy)
      · exact h6 x hx y (by simp)
      · exact _root_.trans (h6 x hx p (by simp)) (h1.1 y (by simp [hy]))
      · exact h6 x hx y (by simp)
      · exact h6 x hx y (by simp [hy])
  · have := h.first; cases u <;> simpa using this
  · have := h.last
    simp only [List.getLast?_append, List.getLast?_cons] at this ⊢
    simpa using this
  · intro a ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | rfl | ha | rfl | ha
    · exact h.count a (by simp [ha])
    · exact h.count a (by simp)
    · exact hm a ha
    · exact h.count a (by simp)
    · exact h.count a (by simp [ha])

theorem loss_middle (u m v : List Knot) (p q : Knot) :
    loss f n (u ++ p :: (m ++ q :: v)) =
      loss f n (u ++ [p]) + loss f n (p :: (m ++ [q])) + loss f n (q :: v) := by
  rw [loss_append u p, ← List.cons_append, loss_append (p :: m) q v]; simp; ring

theorem bins_middle (u m v : List Knot) (p q : Knot) :
    bins (u ++ p :: (m ++ q :: v)) =
      bins (u ++ [p]) + bins (p :: (m ++ [q])) + bins (q :: v) := by
  rw [bins_append u p, ← List.cons_append, bins_append (p :: m) q v]; simp; ring

/-- A place that is not a knot lies inside a bin. -/
theorem exists_bin (h : IsPartition X s) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (ht : ∀ k ∈ s, k.1 ≠ t) : ∃ u p q v, s = u ++ p :: q :: v ∧ p.1 < t ∧ t < q.1 := by
  have key : ∀ (s : List Knot) (p : Knot), p.1 < t → (∀ k ∈ s, k.1 ≠ t) →
      (∃ k ∈ s, t < k.1) → ∃ u a b v, p :: s = u ++ a :: b :: v ∧ a.1 < t ∧ t < b.1 := by
    intro s
    induction s with
    | nil => simp
    | cons a s ih =>
      intro p hp ha hs
      rcases lt_or_gt_of_ne (ha a (by simp)) with hl | hl
      · obtain ⟨k, hk, hk'⟩ := hs
        have : k ∈ s := by
          rcases List.mem_cons.1 hk with rfl | hk
          · exact absurd hk' (not_lt.2 hl.le)
          · exact hk
        obtain ⟨u, b, c, v, e, h⟩ := ih a hl (fun k hk => ha k (by simp [hk])) ⟨k, this, hk'⟩
        exact ⟨p :: u, b, c, v, by rw [e]; rfl, h⟩
      · exact ⟨[], p, a, s, rfl, hp, hl⟩
  cases s with
  | nil => simpa using h.first
  | cons p s =>
    have hp : p = (0, 0) := by simpa using h.first
    have hl : ((1 : ℝ), n) ∈ p :: s := List.mem_of_getLast? h.last
    refine key s p (by simpa [hp] using h0) (fun k hk => ht k (by simp [hk])) ?_
    rcases List.mem_cons.1 hl with e | e
    · rw [hp] at e; simp at e
    · exact ⟨_, e, h1⟩

/-- A lower bound for each bin that telescopes gives a lower bound for the loss. -/
theorem telescope (Ψ : Knot → ℝ) : ∀ (s : List Knot) (p : Knot), (p :: s).IsChain Rel →
    (∀ x ∈ p :: s, ∀ y ∈ p :: s, Rel x y → Ψ y - Ψ x ≤ binLoss f n x y) → ∀ q,
    (p :: s).getLast? = some q → Ψ q - Ψ p ≤ loss f n (p :: s)
  | [], p, _, _, q, hq => by simp at hq; simp [hq, loss]
  | a :: s, p, hc, hb, q, hq => by
    rw [List.isChain_cons_cons] at hc
    have h1 := telescope Ψ s a hc.2
      (fun x hx y hy => hb x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) q
      (by simpa [List.getLast?_cons] using hq)
    have h2 := hb p (by simp) a (by simp) hc.1
    simp only [loss]; linarith

end FreeCuts.Notch
