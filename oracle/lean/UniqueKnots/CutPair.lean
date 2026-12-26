module

public import FreeCuts.Turning
public import Rigid.CommonKnots
public import UniqueKnots.CutSwap
public import UniqueKnots.CutList

/-!
# Two samples, one strictly to the right of the other

Let `X i < X' i` for all `i`. Let the places `z` be best for `X` and the places `z'` best for `X'`,
with the same counts and with high bins. The smaller one of `z i` and `z' i` gives a partition for
`X`, and the larger one a partition for `X'`. By `swap_lt` the sum of the two losses does not rise,
and it falls if `z` and `z'` cross. So they do not cross, and the new partitions are best too
(`exchange`). If a free knot is at the same place in `z` and `z'`, then also its neighbours are, as
the force of both new partitions is zero there (`free_eq`). So one knot that moves to the right
moves all inner knots strictly to the right (`all_move`).
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace UniqueKnots
open FreeCuts Rigid

variable {n N : ℕ} {X X' : Fin n → ℝ} {f : ℝ → ℝ} {ω : ℝ} {z z' : ℕ → ℝ} {c : ℕ → ℕ}

/-- **No force at a free knot.** A knot of a best histogram that is not at an observation can move
to both sides, so the force on it is zero. -/
theorem no_force {p k q : Knot} {u v : List Knot} (hf : IsDensity f)
    (hn : 0 < n) (hc : ContinuousOn f (Ioo 0 1)) (h : IsOptimal f X (u ++ p :: k :: q :: v))
    (hk : ∀ i, X i ≠ k.1) : force f n p k q = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := h.1.two_bins
  have hz := h.1.count k (by simp)
  have hi : k.1 ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt h1, h2.trans_le h3⟩
  have hct := hc.continuousAt (isOpen_Ioo.mem_nhds hi)
  have near : ∀ᶠ t in 𝓝 k.1, below X t = below X k.1 ∧ upto X t = upto X k.1 := by
    have : ∀ᶠ t in 𝓝 k.1, ∀ i, (X i < t ↔ X i < k.1) ∧ (X i ≤ t ↔ X i ≤ k.1) := by
      refine eventually_all.2 fun i => ?_
      rcases (hk i).lt_or_gt with l | l
      · filter_upwards [lt_mem_nhds l] with t ht
        exact ⟨iff_of_true ht l, iff_of_true ht.le l.le⟩
      · filter_upwards [gt_mem_nhds l] with t ht
        exact ⟨iff_of_false ht.le.not_gt l.le.not_gt, iff_of_false ht.not_ge l.not_ge⟩
    filter_upwards [this] with t ht
    simp only [below, upto, (ht _).1, (ht _).2, and_self]
  have hm : IsLocalMin (cutLoss f n p q k) k.1 := by
    filter_upwards [near, lt_mem_nhds h1, gt_mem_nhds h2] with t ht t1 t2
    have := h.2 _ (h.1.remove.insert (z := (t, k.2)) t1 t2 (by
      simp only [ht.1, ht.2]; exact hz))
    linarith [loss_move (f := f) (n := n) u v p k q t]
  exact hm.hasDerivAt_eq_zero (hasDerivAt_cutLoss hf hn hct h1 h2)

theorem min_eq_max {a b : ℝ} (h : min a b = max a b) : a = b := by
  rcases le_total a b with k | k
  · rwa [min_eq_left k, max_eq_right k] at h
  · rw [min_eq_right k, max_eq_left k] at h; exact h.symm

theorem below_anti (h : ∀ i, X i ≤ X' i) (t : ℝ) : below X' t ≤ below X t :=
  Finset.card_le_card fun i => by simpa using fun hi => (h i).trans_lt hi

theorem upto_anti (h : ∀ i, X i ≤ X' i) (t : ℝ) : upto X' t ≤ upto X t :=
  Finset.card_le_card fun i => by simpa using fun hi => (h i).trans hi

theorem upto_mono (X : Fin n → ℝ) {t t' : ℝ} (h : t ≤ t') : upto X t ≤ upto X t' :=
  Finset.card_le_card fun i => by simpa using fun hi => hi.trans h

/-- The smaller places are a partition for `X`. -/
theorem partition_min (hX : ∀ i, X i ≤ X' i) (h : IsPartition X (knots N z c))
    (h' : IsPartition X' (knots N z' c)) :
    IsPartition X (knots N (fun i => min (z i) (z' i)) c) := by
  rw [isPartition_knots] at h h' ⊢
  refine ⟨fun i hi => ⟨min_lt_min (h.1 i hi).1 (h'.1 i hi).1, (h.1 i hi).2⟩,
    ⟨by simp [h.2.1.1, h'.2.1.1], h.2.1.2⟩, ⟨by simp [h.2.2.1.1, h'.2.2.1.1], h.2.2.1.2⟩,
    fun i hi => ?_⟩
  have a := h.2.2.2 i hi
  have b := h'.2.2.2 i hi
  rcases le_total (z i) (z' i) with hz | hz
  · simpa only [min_eq_left hz] using a
  · simp only [min_eq_right hz]
    exact ⟨(below_mono X hz).trans a.1, b.2.trans (upto_anti hX _)⟩

/-- The larger places are a partition for `X'`. -/
theorem partition_max (hX : ∀ i, X i ≤ X' i) (h : IsPartition X (knots N z c))
    (h' : IsPartition X' (knots N z' c)) :
    IsPartition X' (knots N (fun i => max (z i) (z' i)) c) := by
  rw [isPartition_knots] at h h' ⊢
  refine ⟨fun i hi => ⟨max_lt_max (h.1 i hi).1 (h'.1 i hi).1, (h.1 i hi).2⟩,
    ⟨by simp [h.2.1.1, h'.2.1.1], h.2.1.2⟩, ⟨by simp [h.2.2.1.1, h'.2.2.1.1], h.2.2.1.2⟩,
    fun i hi => ?_⟩
  have a := h.2.2.2 i hi
  have b := h'.2.2.2 i hi
  rcases le_total (z i) (z' i) with hz | hz
  · simpa only [max_eq_right hz] using b
  · simp only [max_eq_left hz]
    exact ⟨(below_anti hX _).trans a.1, b.2.trans (upto_mono X' hz)⟩

/-- `swap_lt` for the smaller and the larger ends of two bins. -/
theorem exchange_bin (hf : Integrable f) {l r l' r' : ℝ} {i j : ℕ} (h1 : l < r) (h2 : l' < r')
    (h : High f n ω (l, i) (r, j)) (h' : High f n ω (l', i) (r', j)) :
    binLoss f n (min l l', i) (min r r', j) + binLoss f n (max l l', i) (max r r', j) ≤
      binLoss f n (l, i) (r, j) + binLoss f n (l', i) (r', j) ∧
    ((l < l' ∧ r' < r) ∨ (l' < l ∧ r < r') →
      binLoss f n (min l l', i) (min r r', j) + binLoss f n (max l l', i) (max r r', j) <
        binLoss f n (l, i) (r, j) + binLoss f n (l', i) (r', j)) := by
  have cross : (l < l' ∧ r' < r) ∨ (l' < l ∧ r < r') →
      binLoss f n (min l l', i) (min r r', j) + binLoss f n (max l l', i) (max r r', j) <
        binLoss f n (l, i) (r, j) + binLoss f n (l', i) (r', j) := by
    rintro (⟨a, b⟩ | ⟨a, b⟩)
    · rw [min_eq_left a.le, min_eq_right b.le, max_eq_right a.le, max_eq_left b.le]
      exact swap_lt hf a h2 b h
    · rw [min_eq_right a.le, min_eq_left b.le, max_eq_left a.le, max_eq_right b.le,
        add_comm (binLoss f n (l, i) (r, j))]
      exact swap_lt hf a h1 b h'
  refine ⟨?_, cross⟩
  by_cases hc : (l < l' ∧ r' < r) ∨ (l' < l ∧ r < r')
  · exact (cross hc).le
  push Not at hc
  rcases lt_trichotomy l l' with a | rfl | a
  · have b := hc.1 a
    rw [min_eq_left a.le, min_eq_left b, max_eq_right a.le, max_eq_right b]
  · rw [min_self, max_self]
    rcases le_total r r' with b | b
    · rw [min_eq_left b, max_eq_right b]
    · rw [min_eq_right b, max_eq_left b, add_comm]
  · have b := hc.2 a
    rw [min_eq_right a.le, min_eq_right b, max_eq_left a.le, max_eq_left b, add_comm]

/-- The list of places `z` and the list `z'` are best for `X` and `X'`, all bins are high, and the
counts are the same. -/
structure Pair (f : ℝ → ℝ) (ω : ℝ) (X X' : Fin n → ℝ) (N : ℕ) (z z' : ℕ → ℝ) (c : ℕ → ℕ) :
    Prop where
  le : ∀ i, X i ≤ X' i
  left : IsOptimal f X (knots N z c)
  right : IsOptimal f X' (knots N z' c)
  high : ∀ i < N, High f n ω (z i, c i) (z (i + 1), c (i + 1))
  high' : ∀ i < N, High f n ω (z' i, c i) (z' (i + 1), c (i + 1))

/-- **Exchange.** The smaller places are best for `X`, the larger ones are best for `X'`, and the
two lists do not cross. -/
theorem Pair.exchange (hf : Integrable f) (P : Pair f ω X X' N z z' c) :
    IsOptimal f X (knots N (fun i => min (z i) (z' i)) c) ∧
      IsOptimal f X' (knots N (fun i => max (z i) (z' i)) c) ∧
      ∀ i < N, ¬ ((z i < z' i ∧ z' (i + 1) < z (i + 1)) ∨
        (z' i < z i ∧ z (i + 1) < z' (i + 1))) := by
  have o := (isPartition_knots.1 P.left.1).1
  have o' := (isPartition_knots.1 P.right.1).1
  have p := partition_min P.le P.left.1 P.right.1
  have p' := partition_max P.le P.left.1 P.right.1
  have a := P.left.2 _ p
  have a' := P.right.2 _ p'
  have B := fun i hi => exchange_bin hf (o i hi).1 (o' i hi).1 (P.high i hi) (P.high' i hi)
  have le : loss f n (knots N (fun i => min (z i) (z' i)) c) +
      loss f n (knots N (fun i => max (z i) (z' i)) c) ≤
      loss f n (knots N z c) + loss f n (knots N z' c) := by
    simp only [loss_knots, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => (B i (Finset.mem_range.1 hi)).1
  refine ⟨P.left.of_le p (by linarith), P.right.of_le p' (by linarith), fun i hi hc => ?_⟩
  have lt : loss f n (knots N (fun i => min (z i) (z' i)) c) +
      loss f n (knots N (fun i => max (z i) (z' i)) c) <
      loss f n (knots N z c) + loss f n (knots N z' c) := by
    simp only [loss_knots, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i hi => (B i (Finset.mem_range.1 hi)).1)
      ⟨i, Finset.mem_range.2 hi, (B i hi).2 hc⟩
  linarith

/-- **A free knot that does not move.** Then its two neighbours do not move either. -/
theorem Pair.free_eq (hf : IsDensity f) (hc : ContinuousOn f (Ioo 0 1))
    (P : Pair f ω X X' N z z' c) {i : ℕ} (hi : i + 1 < N) (e : z (i + 1) = z' (i + 1))
    (h : ∀ k, X k ≠ z (i + 1)) (h' : ∀ k, X' k ≠ z' (i + 1)) :
    z i = z' i ∧ z (i + 2) = z' (i + 2) := by
  have o := (isPartition_knots.1 P.left.1).1
  have o' := (isPartition_knots.1 P.right.1).1
  have hn : 0 < n := by
    exact_mod_cast ((P.high i (by omega)).share (o i (by omega)).1).1
  obtain ⟨A, B, -⟩ := P.exchange hf.integrable
  obtain ⟨u, v, es⟩ := split_three (z := fun i => min (z i) (z' i)) (c := c) hi
  obtain ⟨u', v', es'⟩ := split_three (z := fun i => max (z i) (z' i)) (c := c) hi
  have f1 := no_force hf hn hc (es ▸ A) (by simpa [← e] using h)
  have f2 := no_force hf hn hc (es' ▸ B) (by simpa [e] using h')
  simp only [force, ← e, min_self, max_self] at f1 f2
  have g1 := P.high i (by omega)
  have g1' := P.high' i (by omega)
  have g2 := P.high (i + 1) hi
  have g2' := P.high' (i + 1) hi
  have o1 := (o i (by omega)).1
  have o1' := (o' i (by omega)).1
  have o2 := (o (i + 1) hi).1
  have o2' := (o' (i + 1) hi).1
  rw [← e] at g1' g2' o1' o2'
  simp only [show i + 1 + 1 = i + 2 from rfl] at g2 g2' o2 o2'
  have k1 : min (z i) (z' i) < max (z i) (z' i) →
      edge f n (min (z i) (z' i), c i) (z (i + 1), c (i + 1)) (z (i + 1)) <
        edge f n (max (z i) (z' i), c i) (z (i + 1), c (i + 1)) (z (i + 1)) := fun h =>
    edge_left hf.integrable h (max_lt o1 o1') (by
      rcases min_choice (z i) (z' i) with k | k <;> rw [k]
      exacts [g1, g1'])
  have k2 : min (z (i + 2)) (z' (i + 2)) < max (z (i + 2)) (z' (i + 2)) →
      edge f n (z (i + 1), c (i + 1)) (max (z (i + 2)) (z' (i + 2)), c (i + 2)) (z (i + 1)) <
        edge f n (z (i + 1), c (i + 1)) (min (z (i + 2)) (z' (i + 2)), c (i + 2)) (z (i + 1)) :=
    fun h => edge_right hf.integrable (lt_min o2 o2') h (by
      rcases max_choice (z (i + 2)) (z' (i + 2)) with k | k <;> rw [k]
      exacts [g2, g2'])
  by_contra hne
  rw [not_and_or] at hne
  rcases (min_le_max (a := z i) (b := z' i)).lt_or_eq with a | a <;>
    rcases (min_le_max (a := z (i + 2)) (b := z' (i + 2))).lt_or_eq with b | b
  · linarith [k1 a, k2 b]
  · rw [b] at f1; linarith [k1 a]
  · rw [a] at f1; linarith [k2 b]
  · exact hne.elim (fun k => k (min_eq_max a)) fun k => k (min_eq_max b)

/-- **All inner knots move.** Each inner knot is free in both lists, or it lies at the same
observation. If one inner knot moves strictly to the right, then all do. -/
theorem Pair.all_move (hf : IsDensity f) (hc : ContinuousOn f (Ioo 0 1))
    (P : Pair f ω X X' N z z' c) (hX : ∀ i, X i < X' i)
    (tag : ∀ i ≤ N, (∃ k, X k = z i ∧ X' k = z' i) ∨ (∀ k, X k ≠ z i) ∧ ∀ k, X' k ≠ z' i)
    {m : ℕ} (hmN : m < N) (hm : z m < z' m) : ∀ i, 0 < i → i < N → z i < z' i := by
  have no := (P.exchange hf.integrable).2.2
  -- a knot that does not move is free
  have key (i : ℕ) (hi : i + 1 < N) (hne : z i ≠ z' i ∨ z (i + 2) ≠ z' (i + 2)) :
      z (i + 1) ≠ z' (i + 1) := fun e => by
    rcases tag (i + 1) hi.le with ⟨k, a, b⟩ | ⟨a, b⟩
    · exact ((hX k).trans_eq (b.trans (e.symm.trans a.symm))).false
    · obtain ⟨a, b⟩ := P.free_eq hf hc hi e a b
      exact hne.elim (fun h => h a) fun h => h b
  have up : ∀ i, m ≤ i → i < N → z i < z' i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hm
    | succ i hi ih =>
      intro hN
      have a := ih (by omega)
      refine lt_of_le_of_ne ?_ (key i hN (.inl a.ne))
      by_contra! b
      exact no i (by omega) (.inl ⟨a, b⟩)
  have down : ∀ d i, i + d = m → 0 < i → i < N → z i < z' i := by
    intro d
    induction d with
    | zero => rintro i rfl _ _; exact hm
    | succ d ih =>
      intro i hi h0 hN
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have a : z (i + 2) < z' (i + 2) := ih (i + 2) (by omega) (by omega) (by omega)
      refine lt_of_le_of_ne ?_ (key i hN (.inr a.ne))
      by_contra! b
      exact no (i + 1) hN (.inr ⟨b, a⟩)
  intro i h0 hN
  rcases le_total m i with h | h
  · exact up i h hN
  · exact down (m - i) i (by omega) h0 hN

end UniqueKnots
