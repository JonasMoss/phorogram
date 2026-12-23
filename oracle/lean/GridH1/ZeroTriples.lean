module

public import GridH1.StopCell

/-! # Triples of consecutive knots and dyadic cells

A pair of adjacent bins is a triple y j, y (j+1), y (j+2) of knots. Take the last depth at which one
dyadic cell contains it. The middle of this cell lies between y j and y (j+2), so one cell is used
by at most two triples. So a set of triples has at most twice as many elements as there are cells
that contain one of them, summed over the depths. Triples that lie in one cell of the last depth M
are counted separately, by their observations. -/

open Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {y : ℕ → ℝ} {J : Finset ℕ} {M N : ℕ}

/-- One cell of depth N contains the triple. -/
def Same (y : ℕ → ℝ) (N j : ℕ) : Prop := cellOf N (y j) = cellOf N (y (j+2))

/-- The cells of depth N that contain a triple of J. -/
def tripleCells (y : ℕ → ℝ) (J : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (J.filter (Same y N)).image fun j => cellOf N (y j)

/-- The triples are ordered, in (0,1]. -/
structure Ordered (y : ℕ → ℝ) (J : Finset ℕ) : Prop where
  pos : ∀ j ∈ J, 0 < y j
  le : ∀ j ∈ J, y j ≤ y (j+2)
  one : ∀ j ∈ J, y (j+2) ≤ 1
  next : ∀ i ∈ J, ∀ j ∈ J, i+2 ≤ j → y (i+2) ≤ y j

theorem split_card (h : Ordered y J) (N : ℕ) :
    (J.filter fun j => Same y N j ∧ ¬ Same y (N+1) j).card ≤ 2*(tripleCells y J N).card := by
  set F := J.filter fun j => Same y N j ∧ ¬ Same y (N+1) j
  have h1 : F.card ≤ 2*(F.image fun j => cellOf N (y j)).card := by
    refine Finset.card_le_mul_card_image F 2 fun c _ => ?_
    set E := F.filter fun j => cellOf N (y j) = c
    rcases E.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image E id hne
    have half {j : ℕ} (hj : j ∈ E) :
        cellOf (N+1) (y j) = 2*c ∧ cellOf (N+1) (y (j+2)) = 2*c+1 := by
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj1, hj3, hj4⟩ := Finset.mem_filter.mp hj1
      have h0 := h.pos j hj1
      have hle := h.le j hj1
      have e1 := cellOf_div (N := N+1) (j := 1) (by omega) h0
      have e2 := cellOf_div (N := N+1) (j := 1) (by omega) (h0.trans_le hle)
      have hm := cellOf_mono (N+1) hle
      rw [Nat.add_sub_cancel, pow_one] at e1 e2
      unfold Same at hj3 hj4
      omega
    have hsub : E ⊆ {a, a+1} := by
      intro b hb
      have h2 : a ≤ b := hmin b hb
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hJ {j} (hj : j ∈ E) : j ∈ J :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have h3 := cellOf_mono (N+1) (h.next a (hJ ha) b (hJ hb) (by omega))
      have h4 := (half ha).2
      have h5 := (half hb).1
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  refine h1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.image_subset_image ?_)))
  intro j hj
  obtain ⟨h2, h3, -⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨h2, h3⟩

/-- **Triples and cells.** -/
theorem triples_split (h : Ordered y J) (M : ℕ) :
    J.card ≤ 2*∑ N ∈ Finset.range M, (tripleCells y J N).card + (J.filter (Same y M)).card := by
  have hsub : J ⊆ ((Finset.range M).biUnion fun N =>
      J.filter fun j => Same y N j ∧ ¬ Same y (N+1) j) ∪ J.filter (Same y M) := by
    intro j hj
    by_cases hM : Same y M j
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hM⟩)
    refine Finset.mem_union_left _ ?_
    have hex : ∃ N, ¬ Same y N j := ⟨M, hM⟩
    have h0 : Same y 0 j := by
      have h1 := cellOf_lt (N := 0) (h.pos j hj) ((h.le j hj).trans (h.one j hj))
      have h2 := cellOf_lt (N := 0) ((h.pos j hj).trans_le (h.le j hj)) (h.one j hj)
      rw [pow_zero] at h1 h2
      unfold Same; omega
    have h1 : Nat.find hex ≠ 0 := fun h1 => (h1 ▸ Nat.find_spec hex) h0
    have h2 : Nat.find hex ≤ M := Nat.find_min' hex hM
    refine Finset.mem_biUnion.mpr ⟨Nat.find hex - 1, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hj, ?_, ?_⟩⟩
    · exact not_not.mp (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
    · rw [Nat.sub_add_cancel (by omega)]; exact Nat.find_spec hex
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ?_ _))
  rw [Finset.mul_sum]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun N _ => split_card h N)

/-- If every triple of J holds a point z i with y j ≤ z i < y (j+2), then the number of triples is
at most twice the number of these points. -/
theorem triples_points {n : ℕ} {z : Fin n → ℝ} {J : Finset ℕ} {S : Finset (Fin n)}
    (hnext : ∀ i ∈ J, ∀ j ∈ J, i+2 ≤ j → y (i+2) ≤ y j)
    (hz : ∀ j ∈ J, ∃ i ∈ S, y j ≤ z i ∧ z i < y (j+2)) : J.card ≤ 2*S.card := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp
  have : Nonempty (Fin n) := ⟨(hz j₀ hj₀).choose⟩
  choose! p hp using hz
  have h1 : J.card ≤ 2*(J.image p).card := by
    refine Finset.card_le_mul_card_image J 2 fun c _ => ?_
    set E := J.filter fun j => p j = c
    rcases E.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image E id hne
    have hsub : E ⊆ {a, a+1} := by
      intro b hb
      have h2 : a ≤ b := hmin b hb
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
      have h3 := hnext a ha1 b hb1 (by omega)
      have h4 := (hp a ha1).2.2
      have h5 := (hp b hb1).2.1
      rw [ha2] at h4
      rw [hb2] at h5
      linarith
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  exact h1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card
    (Finset.image_subset_iff.mpr fun j hj => (hp j hj).1)))

end OracleCount.GridH1
