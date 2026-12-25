module

public import FreeCuts.NotchList

/-!
# Partitions as sequences

Two partitions with the same counts are compared knot by knot. For this a list of knots is written
with a sequence `z` of places and a sequence `c` of counts.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace UniqueKnots
open FreeCuts

variable {n N : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {z : ℕ → ℝ} {c : ℕ → ℕ}

/-- The knots number `0` to `N` with the places `z` and the counts `c`. -/
def knots (N : ℕ) (z : ℕ → ℝ) (c : ℕ → ℕ) : List Knot :=
  (List.range (N + 1)).map fun i => (z i, c i)

theorem mem_knots {k : Knot} : k ∈ knots N z c ↔ ∃ i ≤ N, (z i, c i) = k := by
  simp [knots]

/-- Every list with `N + 1` members has this form. -/
theorem knots_of_list {s : List Knot} (h : s.length = N + 1) :
    s = knots N (fun i => (s.getD i (0, 0)).1) fun i => (s.getD i (0, 0)).2 := by
  refine List.ext_getElem (by simp [knots, h]) fun i h1 h2 => ?_
  simp [knots, List.getElem?_eq_getElem h1]

theorem isPartition_knots : IsPartition X (knots N z c) ↔
    (∀ i < N, z i < z (i + 1) ∧ c i ≤ c (i + 1)) ∧ (z 0 = 0 ∧ c 0 = 0) ∧ (z N = 1 ∧ c N = n) ∧
      ∀ i ≤ N, below X (z i) ≤ c i ∧ c i ≤ upto X (z i) := by
  have h1 : (knots N z c).IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) ↔
      ∀ i < N, z i < z (i + 1) ∧ c i ≤ c (i + 1) := by
    rw [knots, List.isChain_map]
    exact List.isChain_range_succ _ _
  have h2 : (knots N z c).head? = some (0, 0) ↔ z 0 = 0 ∧ c 0 = 0 := by
    simp [knots, List.range_succ_eq_map]
  have h3 : (knots N z c).getLast? = some (1, n) ↔ z N = 1 ∧ c N = n := by
    simp [knots, List.range_succ]
  have h4 : (∀ p ∈ knots N z c, below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1) ↔
      ∀ i ≤ N, below X (z i) ≤ c i ∧ c i ≤ upto X (z i) := by
    simp [knots]
  exact ⟨fun h => ⟨h1.1 h.chain, h2.1 h.first, h3.1 h.last, h4.1 h.count⟩,
    fun h => ⟨h1.2 h.1, h2.2 h.2.1, h3.2 h.2.2.1, h4.2 h.2.2.2⟩⟩

theorem loss_knots (f : ℝ → ℝ) (n : ℕ) : ∀ (N : ℕ) (z : ℕ → ℝ) (c : ℕ → ℕ),
    loss f n (knots N z c) =
      ∑ i ∈ Finset.range N, binLoss f n (z i, c i) (z (i + 1), c (i + 1))
  | 0, z, c => by simp [knots, loss]
  | N + 1, z, c => by
    have e : knots (N + 1) z c =
        (z 0, c 0) :: knots N (fun i => z (i + 1)) fun i => c (i + 1) := by
      simp [knots, List.range_succ_eq_map (n := N + 1), Function.comp_def]
    have e' : knots N (fun i => z (i + 1)) (fun i => c (i + 1)) =
        (z 1, c 1) :: ((List.range N).map Nat.succ).map fun i => (z (i + 1), c (i + 1)) := by
      simp [knots, List.range_succ_eq_map]
    rw [Finset.sum_range_succ', ← loss_knots f n N (fun i => z (i + 1)) fun i => c (i + 1), e]
    conv_lhs => rw [e', loss, ← e']
    ring

/-- The bin number `i` in the list. -/
theorem split_two {i : ℕ} (hi : i < N) : ∃ u v,
    knots N z c = u ++ (z i, c i) :: (z (i + 1), c (i + 1)) :: v := by
  refine ⟨(knots N z c).take i, (knots N z c).drop (i + 2), ?_⟩
  have hl : (knots N z c).length = N + 1 := by simp [knots]
  conv_lhs => rw [← List.take_append_drop i (knots N z c),
    List.drop_eq_getElem_cons (by omega : i < (knots N z c).length),
    List.drop_eq_getElem_cons (by omega : i + 1 < (knots N z c).length)]
  simp [knots]

/-- Two neighbouring bins in the list. -/
theorem split_three {i : ℕ} (hi : i + 1 < N) : ∃ u v,
    knots N z c = u ++ (z i, c i) :: (z (i + 1), c (i + 1)) :: (z (i + 2), c (i + 2)) :: v := by
  refine ⟨(knots N z c).take i, (knots N z c).drop (i + 3), ?_⟩
  have hl : (knots N z c).length = N + 1 := by simp [knots]
  conv_lhs => rw [← List.take_append_drop i (knots N z c),
    List.drop_eq_getElem_cons (by omega : i < (knots N z c).length),
    List.drop_eq_getElem_cons (by omega : i + 1 < (knots N z c).length),
    List.drop_eq_getElem_cons (by omega : i + 1 + 1 < (knots N z c).length)]
  simp [knots]

end UniqueKnots
