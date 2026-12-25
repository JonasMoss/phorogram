module

public import FreeCuts.NotchFlat
public import FreeCuts.NotchEnd

/-!
# Cuts in a flat that cost nothing

The single bin over a flat with `c` observations can be cut at every place `α + (j/c)(β - α)` with
exactly `j` observations of the flat to its left. All bins then have the same height, so the loss
does not change, and the number of occupied bins grows by the number of cuts.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts.Notch

variable {n : ℕ} {X : Fin n → ℝ} {f F : ℝ → ℝ} {p q : Knot} {s u v m : List Knot}
variable {α β : ℝ}

/-- The knot with `j` of the `c` observations to its left, on the line from `p` to the end `β`. -/
def lineKnot (p : Knot) (β : ℝ) (c j : ℕ) : Knot := (p.1 + (j : ℝ) / c * (β - p.1), p.2 + j)

theorem line_rel {c i j : ℕ} (hc : 0 < c) (hp : p.1 < β) (hij : i < j) :
    Rel (lineKnot p β c i) (lineKnot p β c j) := by
  have h1 : (i : ℝ) < j := by exact_mod_cast hij
  have h2 : 0 < β - p.1 := sub_pos.2 hp
  refine ⟨?_, by simp [lineKnot]; omega⟩
  simp only [lineKnot]
  gcongr

/-- Loss and number of bins of knots on one line. -/
theorem line_loss (hF : Reg f F) (hn : 0 < n) {c : ℕ} (hc : 0 < c) (hp : p.1 < β) :
    ∀ (l : List ℕ) (x : ℕ), (x :: l).IsChain (· < ·) → ∀ y, (x :: l).getLast? = some y →
      loss f n ((x :: l).map (lineKnot p β c)) =
        ((c : ℝ) / (n * (β - p.1))) ^ 2 * ((lineKnot p β c y).1 - (lineKnot p β c x).1) -
          2 * ((c : ℝ) / (n * (β - p.1))) * (F (lineKnot p β c y).1 - F (lineKnot p β c x).1) ∧
      bins ((x :: l).map (lineKnot p β c)) = l.length
  | [], x, _, y, hy => by
    simp at hy; subst hy; simp [loss, bins]
  | a :: l, x, h, y, hy => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨h1, h2⟩ := line_loss hF hn hc hp l a h.2 y (by simpa [List.getLast?_cons] using hy)
    have hr := line_rel (p := p) (β := β) hc hp h.1
    have h3 : 0 < β - p.1 := sub_pos.2 hp
    have h4 : (0 : ℝ) < (a : ℝ) - x := by
      have : (x : ℝ) < a := by exact_mod_cast h.1
      linarith
    have hh : height n (lineKnot p β c x) (lineKnot p β c a) = (c : ℝ) / (n * (β - p.1)) := by
      have e : p.1 + (a : ℝ) / c * (β - p.1) - (p.1 + (x : ℝ) / c * (β - p.1)) =
          ((a : ℝ) - x) * ((β - p.1) / c) := by ring
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      have c0 : (0 : ℝ) < c := by exact_mod_cast hc
      simp only [height, lineKnot]
      rw [e]; push_cast; field_simp; ring
    constructor
    · rw [List.map_cons] at h1 ⊢
      rw [List.map_cons, loss, ← List.map_cons, List.map_cons, h1, binLoss, hh, hF.int]
      ring
    · rw [List.map_cons] at h2 ⊢
      rw [List.map_cons, bins, h2, ite_eq_left, List.length_cons, add_comm]
      simp [lineKnot]; exact h.1

/-- The bin from `p` to `q` can be cut at all places of `J` without a change of the loss. -/
theorem exists_line (hF : Reg f F) (hn : 0 < n) (hpq : p.1 < q.1) {c : ℕ} (hc : 0 < c)
    (hq : q.2 = p.2 + c) (J : Finset ℕ) (hJ : ∀ j ∈ J, 0 < j ∧ j < c) :
    ∃ m : List Knot, (p :: (m ++ [q])).IsChain Rel ∧
      (∀ x ∈ m, ∃ j ∈ J, x = lineKnot p q.1 c j) ∧
      loss f n (p :: (m ++ [q])) = loss f n [p, q] ∧
      bins (p :: (m ++ [q])) = bins [p, q] + J.card := by
  have c0 : (c : ℝ) ≠ 0 := by positivity
  have k0 : lineKnot p q.1 c 0 = p := by simp [lineKnot]
  have kc : lineKnot p q.1 c c = q := by
    unfold lineKnot; rw [div_self c0, ← hq]; ext <;> simp
  have hl : (0 :: (J.sort (· ≤ ·) ++ [c])).Pairwise (· < ·) := by
    simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, Finset.mem_sort]
    refine ⟨?_, J.sortedLT_sort.pairwise, by simp, ?_⟩
    · rintro a (ha | ha)
      · exact (hJ a ha).1
      · simp at ha; omega
    · intro a ha b hb; simp at hb; rw [hb]; exact (hJ a ha).2
  have e : p :: ((J.sort (· ≤ ·)).map (lineKnot p q.1 c) ++ [q]) =
      (0 :: (J.sort (· ≤ ·) ++ [c])).map (lineKnot p q.1 c) := by simp [k0, kc]
  have e' : [p, q] = [0, c].map (lineKnot p q.1 c) := by simp [k0, kc]
  have h1 := line_loss (f := f) (n := n) hF hn hc hpq (J.sort (· ≤ ·) ++ [c]) 0
    (List.isChain_iff_pairwise.2 hl) c (by simp [List.getLast?_cons])
  have h2 := line_loss (f := f) (n := n) hF hn hc hpq [c] 0 (by simp [hc]) c (by simp)
  refine ⟨(J.sort (· ≤ ·)).map (lineKnot p q.1 c), ?_, ?_, ?_, ?_⟩
  · rw [e, chain_iff, List.pairwise_map]
    exact hl.imp fun h => line_rel hc hpq h
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact ⟨j, by simpa using hj, rfl⟩
  · rw [e, e', h1.1, h2.1]
  · rw [e, e', h1.2, h2.2]; simp [add_comm]

/-- If a middle part between `p` and `q` costs no less than another list `m'`, it can be replaced
by `m'` in an optimal partition. All knots outside stay. -/
theorem swap (h : IsOptimal f X s) (hp : p ∈ s) (hq : q ∈ s) (hpq : p.1 < q.1) {m' : List Knot}
    (hc : (p :: (m' ++ [q])).IsChain Rel)
    (hm : ∀ x ∈ m', below X x.1 ≤ x.2 ∧ x.2 ≤ upto X x.1)
    (hl : ∀ m, (p :: (m ++ [q])).IsChain Rel → (∀ x ∈ m, x ∈ s) →
      loss f n (p :: (m' ++ [q])) ≤ loss f n (p :: (m ++ [q]))) :
    ∃ s', IsOptimal f X s' ∧ (∀ k ∈ s, ¬(p.1 < k.1 ∧ k.1 < q.1) → k ∈ s') ∧
      (∀ k ∈ s', k ∈ m' ∨ k ∈ s ∧ ¬(p.1 < k.1 ∧ k.1 < q.1)) ∧
      ∃ m, (∀ x ∈ m, x ∈ s ∧ p.1 < x.1 ∧ x.1 < q.1) ∧
        bins s' + bins (p :: (m ++ [q])) = bins s + bins (p :: (m' ++ [q])) := by
  obtain ⟨u, m, v, rfl⟩ := exists_split h.1 hp hq hpq
  obtain ⟨-, hu, hmid, hv⟩ := places h.1
  refine ⟨u ++ p :: (m' ++ q :: v), h.of_le (replace h.1 hc hm) ?_, ?_, ?_, m, ?_, ?_⟩
  · rw [loss_middle, loss_middle]
    linarith [hl m (middle_chain h.1) fun x hx => by simp [hx]]
  · intro k hk hk'
    simp only [List.mem_append, List.mem_cons] at hk ⊢
    rcases hk with h | h | h | h | h
    · tauto
    · tauto
    · exact absurd (hmid k h) hk'
    · tauto
    · tauto
  · intro k hk
    simp only [List.mem_append, List.mem_cons] at hk ⊢
    rcases hk with h | rfl | h | rfl | h
    · exact .inr ⟨.inl h, fun h' => absurd (hu k h) (not_lt.2 h'.1.le)⟩
    · exact .inr ⟨by simp, fun h' => lt_irrefl _ h'.1⟩
    · exact .inl h
    · exact .inr ⟨by simp, fun h' => lt_irrefl _ h'.2⟩
    · exact .inr ⟨by simp [h], fun h' => absurd (hv k h) (not_lt.2 h'.2.le)⟩
  · exact fun x hx => ⟨by simp [hx], hmid x hx⟩
  · rw [bins_middle, bins_middle]; omega

end FreeCuts.Notch
