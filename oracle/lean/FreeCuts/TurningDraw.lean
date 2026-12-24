module

public import FreeCuts.Basic

/-!
# Partitions that draw the same histogram

If two partitions draw the same function, every right end of a piece of constant height is a knot
of both. So the numbers of occupied bins differ by at most the number of free knots.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {p q : Knot} {s s' u v : List Knot}

/-- The histogram as a function: on the bin from `p` to `q` it has the value `height n p q`. -/
def drawing (n : ℕ) : List Knot → ℝ → ℝ
  | p :: q :: s => fun x => if p.1 ≤ x ∧ x < q.1 then height n p q else drawing n (q :: s) x
  | _ => 0

theorem IsPartition.pairwise (h : IsPartition X s) : s.Pairwise fun p q => p.1 < q.1 := by
  have := List.isChain_iff_pairwise.1 ((List.isChain_map _).2 (h.chain.imp fun _ _ h => h.1))
  rwa [List.pairwise_map] at this

theorem IsPartition.mem_Icc (h : IsPartition X s) : ∀ a ∈ s, a.1 ∈ Icc (0 : ℝ) 1 := by
  intro a ha
  have hp := h.pairwise
  constructor
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_rfl
    · exact ((List.pairwise_cons.1 hp).1 a ha).le
  · obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.1 h.last
    rcases List.mem_append.1 ha with ha | ha
    · exact ((List.pairwise_append.1 hp).2.2 a ha (1, n) (by simp)).le
    · rw [List.mem_singleton.1 ha]

/-- Two consecutive knots of a partition. -/
theorem IsPartition.bin (h : IsPartition X (u ++ p :: q :: v)) :
    0 ≤ p.1 ∧ p.1 < q.1 ∧ q.1 ≤ 1 ∧ p.2 ≤ q.2 := by
  have hc := h.chain
  rw [List.isChain_append] at hc
  simp only [List.isChain_cons_cons] at hc
  exact ⟨(h.mem_Icc p (by simp)).1, hc.2.1.1.1, (h.mem_Icc q (by simp)).2, hc.2.1.1.2⟩

theorem drawing_eq (u : List Knot) (hs : (u ++ p :: q :: v).Pairwise fun p q => p.1 < q.1)
    {x : ℝ} (h1 : p.1 < x) (h2 : x < q.1) : drawing n (u ++ p :: q :: v) x = height n p q := by
  induction u with
  | nil => simp [drawing, h1.le, h2]
  | cons a u ih =>
    have ih := ih (List.pairwise_cons.1 hs).2
    cases u with
    | nil => simp only [List.cons_append, List.nil_append, drawing] at ih ⊢
             rw [ite_eq_right (fun h => h.2.not_gt h1)]; exact ih
    | cons b u =>
      have : b.1 < p.1 :=
        (List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).1 p (by simp)
      simp only [List.cons_append, drawing] at ih ⊢
      rw [ite_eq_right (fun h => (h.2.trans this).not_gt h1)]; exact ih

/-- The bin that contains the points just left of `r`. -/
theorem exists_bin {r : ℝ} (s : List Knot) (p : Knot) (h1 : p.1 < r)
    (h2 : r ≤ ((p :: s).getLast (by simp)).1) :
    ∃ u a b v, p :: s = u ++ a :: b :: v ∧ a.1 < r ∧ r ≤ b.1 := by
  induction s generalizing p with
  | nil => exact absurd h1 (not_lt.2 (by simpa using h2))
  | cons q s ih =>
    by_cases hq : r ≤ q.1
    · exact ⟨[], p, q, s, rfl, h1, hq⟩
    · obtain ⟨u, a, b, v, e, h⟩ := ih q (not_le.1 hq) (by simpa using h2)
      exact ⟨p :: u, a, b, v, by rw [e]; rfl, h⟩

/-- The right ends of the occupied bins. -/
def ends : List Knot → Finset ℝ
  | p :: q :: s => if p.2 < q.2 then insert q.1 (ends (q :: s)) else ends (q :: s)
  | _ => ∅

theorem card_ends_le (s : List Knot) : (ends s).card ≤ bins s := by
  induction s with
  | nil => simp [ends]
  | cons p s ih =>
    cases s with
    | nil => simp [ends]
    | cons q s =>
      simp only [ends, bins]
      split_ifs
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · omega

theorem mem_ends (u : List Knot) (h : p.2 < q.2) : q.1 ∈ ends (u ++ p :: q :: v) := by
  induction u with
  | nil => simp [ends, h]
  | cons a u ih =>
    cases u with
    | nil => simp only [List.cons_append, List.nil_append, ends] at ih ⊢
             split_ifs <;> simp_all
    | cons b u =>
      simp only [List.cons_append, ends] at ih ⊢
      split_ifs
      · exact Finset.mem_insert_of_mem ih
      · exact ih

/-- If every occupied bin ends at a free knot or in `B`, there are at most `freeKnots + #B`. -/
theorem bins_le_of_ends (B : Finset ℝ) (s : List Knot) (p : Knot)
    (hs : (p :: s).IsChain fun p q => p.1 < q.1)
    (h : ∀ u a b v, p :: s = u ++ a :: b :: v → a.2 < b.2 →
      (∀ c w, v = c :: w → ¬ (b.2 < c.2 ∧ height n a b = height n b c)) → b.1 ∈ B) :
    bins (p :: s) ≤ freeKnots n (p :: s) + (B.filter (p.1 < ·)).card := by
  induction s generalizing p with
  | nil => simp [bins]
  | cons q s ih =>
    rw [List.isChain_cons_cons] at hs
    have ih := ih q hs.2 fun u a b v e => h (p :: u) a b v (by rw [e]; rfl)
    have sub : B.filter (q.1 < ·) ⊆ B.filter (p.1 < ·) :=
      Finset.monotone_filter_right _ fun _ _ => hs.1.trans
    have h0 := Finset.card_le_card sub
    have h1 (hq : q.1 ∈ B) : (B.filter (q.1 < ·)).card + 1 ≤ (B.filter (p.1 < ·)).card := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨q.1, ?_, ?_⟩)
      · simp [hq, hs.1]
      · simp
    have h2 := h [] p q s rfl
    cases s with
    | nil =>
      simp only [bins, freeKnots] at ih ⊢
      split_ifs with ho
      · have := h1 (h2 ho (by simp)); omega
      · omega
    | cons c s =>
      rw [bins, freeKnots]
      by_cases ho : p.2 < q.2
      · by_cases hf : q.2 < c.2 ∧ height n p q = height n q c
        · rw [ite_eq_left ho, ite_eq_left ⟨ho, hf⟩]; omega
        · have := h1 (h2 ho (by rintro _ _ ⟨⟩; exact hf))
          rw [ite_eq_left ho, ite_eq_right (fun h => hf h.2)]; omega
      · rw [ite_eq_right ho]; omega

theorem exists_eq_of_ae {g g' : ℝ → ℝ} (h : g =ᵐ[volume] g') {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, g x = g' x := by
  by_contra! hne
  have : volume (Ioo a b) = 0 := measure_mono_null (fun x hx => hne x hx) (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

/-- Two partitions that draw the same histogram: the numbers of occupied bins differ by at most the
number of free knots. -/
theorem IsPartition.bins_le_of_drawing (h : IsPartition X s) (h' : IsPartition X s')
    (e : drawing n s =ᵐ[volume] drawing n s') : bins s ≤ freeKnots n s + bins s' := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
  refine (bins_le_of_ends (n := n) (ends s') t (0, 0) (h.chain.imp fun _ _ h => h.1) ?_).trans
    (Nat.add_le_add_left ((Finset.card_filter_le _ _).trans (card_ends_le s')) _)
  intro u p q v hs ho hf
  rw [hs] at h e
  have hb := h.bin
  have hn : 0 < n := by have := (h.count q (by simp)).2.trans (upto_le X q.1); omega
  have hH : 0 < height n p q := div_pos (sub_pos.2 (by exact_mod_cast ho))
    (mul_pos (by exact_mod_cast hn) (sub_pos.2 hb.2.1))
  -- the bin of `s'` just left of `q`
  obtain ⟨t', rfl⟩ := List.head?_eq_some_iff.1 h'.first
  have hl : ((0, 0) :: t').getLast (by simp) = (1, n) := by
    have := h'.last; rw [List.getLast?_eq_some_getLast (by simp)] at this; simpa using this
  obtain ⟨u', a, b, v', hs', ha, hq⟩ := exists_bin (r := q.1) t' (0, 0)
    (hb.1.trans_lt hb.2.1) (by rw [hl]; exact hb.2.2.1)
  rw [hs'] at h' e ⊢
  have hb' := h'.bin
  obtain ⟨x, hx, ex⟩ := exists_eq_of_ae e (max_lt hb.2.1 ha)
  have hx1 := max_lt_iff.1 hx.1
  rw [drawing_eq u h.pairwise hx1.1 hx.2, drawing_eq u' h'.pairwise hx1.2 (hx.2.trans_le hq)] at ex
  have hab : a.2 < b.2 := by
    refine lt_of_le_of_ne hb'.2.2.2 fun h0 => ?_
    rw [ex, height, h0] at hH
    simp at hH
  rcases hq.eq_or_lt with hq | hq
  · rw [hq]; exact mem_ends u' hab
  -- otherwise this bin goes on to the right of `q`, and `q` is a free knot
  exfalso
  cases v with
  | nil =>
    have : q = (1, n) := by simpa using h.last
    rw [this] at hq
    exact hq.not_ge hb'.2.2.1
  | cons c w =>
    have h2 : IsPartition X ((u ++ [p]) ++ q :: c :: w) := by simpa using h
    have hc := h2.bin
    obtain ⟨y, hy, ey⟩ := exists_eq_of_ae e (lt_min hc.2.1 hq)
    have hy2 := lt_min_iff.1 hy.2
    rw [drawing_eq u' h'.pairwise (ha.trans hy.1) hy2.2, ← ex,
      show u ++ p :: q :: c :: w = (u ++ [p]) ++ q :: c :: w by simp,
      drawing_eq _ h2.pairwise hy.1 hy2.1] at ey
    refine hf c w rfl ⟨lt_of_le_of_ne hc.2.2.2 fun h0 => ?_, ey.symm⟩
    rw [← ey, height, h0] at hH
    simp at hH

end FreeCuts
