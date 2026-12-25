module

public import OneCount.High
public import UniqueKnots.CutPair

/-!
# Two samples, one strictly to the right of the other

This is the local version of `UniqueKnots/CutPair.lean`. Let `X i < X' i` for all `i`. Let the
places `z` be best for `X` between its two ends, and the places `z'` for `X'`, with the same counts
and with high bins. If both ends move to the right, then all knots do (`Two.lt`).

Proof: the smaller places are best for `X` and the larger ones for `X'`, and no two bins cross
(`Two.exchange`). Take the first knot that does not move to the right. Then it is at the same place
`x` in both lists. As `X i < X' i`, the observations of `X` on the left of `x` include those of `X'`
at `x` and on its left. So the knot can move to the left for `X` and to the right for `X'`, and the
force on it is at most zero in the smaller list, and at least zero in the larger one. But the force
gets smaller if the neighbours move to the right, a contradiction.
-/

open MeasureTheory Set Filter TameBins
open scoped Topology
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot below upto loss binLoss)
open UniqueKnots (High knots mem_knots)
open Rigid (edge IsSeg)

variable {n N : ℕ} {X X' : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {ω : ℝ} {z z' : ℕ → ℝ} {c : ℕ → ℕ}
  {p k q P Q : Knot} {u v : List Knot} {A : Set Knot}

theorem isSeg_knots : IsSeg A P Q (knots N z c) ↔
    (∀ i < N, z i < z (i + 1) ∧ c i ≤ c (i + 1)) ∧ (z 0, c 0) = P ∧ (z N, c N) = Q ∧
      ∀ i ≤ N, (z i, c i) ∈ A := by
  have h1 : (knots N z c).IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) ↔
      ∀ i < N, z i < z (i + 1) ∧ c i ≤ c (i + 1) := by
    rw [knots, List.isChain_map]
    exact List.isChain_range_succ _ _
  have h2 : (knots N z c).head? = some P ↔ (z 0, c 0) = P := by
    simp [knots, List.range_succ_eq_map]
  have h3 : (knots N z c).getLast? = some Q ↔ (z N, c N) = Q := by
    simp [knots, List.range_succ]
  have h4 : (∀ p ∈ knots N z c, p ∈ A) ↔ ∀ i ≤ N, (z i, c i) ∈ A := by simp [knots]
  exact ⟨fun h => ⟨h1.1 h.chain, h2.1 h.first, h3.1 h.last, h4.1 h.mem⟩,
    fun h => ⟨h1.2 h.1, h2.2 h.2.1, h3.2 h.2.2.1, h4.2 h.2.2.2⟩⟩

/-- An inner knot can move to `t`, if the count allows it. -/
theorem seg_move (h : Rigid.IsBest f n A P Q (u ++ p :: k :: q :: v)) {t : ℝ}
    (h1 : p.1 < t) (h2 : t < q.1) (ht : (t, k.2) ∈ A) :
    loss f n (u ++ p :: k :: q :: v) ≤ loss f n (u ++ p :: (t, k.2) :: q :: v) := by
  obtain ⟨⟨a, b, d, e⟩, hb⟩ := h
  refine hb _ ⟨?_, ?_, ?_, fun y hy => ?_⟩
  · simp only [List.isChain_append, List.isChain_cons_cons] at a ⊢
    exact ⟨a.1, ⟨⟨h1, a.2.1.1.2⟩, ⟨h2, a.2.1.2.1.2⟩, a.2.1.2.2⟩, by simpa using a.2.2⟩
  · cases u <;> simpa using b
  · simpa [List.getLast?_append, List.getLast?_cons_cons] using d
  · simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | rfl | hy | hy
    · exact e y (by simp [hy])
    · exact e y (by simp)
    · exact ht
    · exact e y (by simp [hy])
    · exact e y (by simp [hy])

/-- The derivative of the loss in the place of an inner knot. -/
theorem seg_deriv (hf : Density f) (hn : 0 < n) (hc : ContinuousAt f k.1)
    (h : (u ++ p :: k :: q :: v).Pairwise FreeCuts.Notch.Rel) :
    HasDerivAt (fun t => loss f n (u ++ p :: (t, k.2) :: q :: v))
      (edge f n k q k.1 - edge f n p k k.1) k.1 := by
  have := hasDerivAt_loss (u := u ++ [p]) (z := k) (v := q :: v) hf hn hc (by simpa using h)
  simpa [redge] using this

/-- **Two best lists for two samples**, with the same counts and with high bins. The sample `X'` and
both ends of its list lie strictly to the right. -/
structure Two (f : ℝ → ℝ) (D : Set ℝ) (ω : ℝ) (X X' : Fin n → ℝ) (N : ℕ) (z z' : ℕ → ℝ)
    (c : ℕ → ℕ) : Prop where
  move : ∀ i, X i < X' i
  left : Rigid.IsBest f n (Gap.knots D X) (z 0, c 0) (z N, c N) (knots N z c)
  right : Rigid.IsBest f n (Gap.knots D X') (z' 0, c 0) (z' N, c N) (knots N z' c)
  high : ∀ i < N, High f n ω (z i, c i) (z (i + 1), c (i + 1))
  high' : ∀ i < N, High f n ω (z' i, c i) (z' (i + 1), c (i + 1))
  first : z 0 < z' 0
  last : z N < z' N

/-- **Exchange.** The smaller places are best for `X`, the larger ones are best for `X'`, and no two
bins cross. -/
theorem Two.exchange (hf : Integrable f) (P : Two f D ω X X' N z z' c) :
    Rigid.IsBest f n (Gap.knots D X) (z 0, c 0) (z N, c N)
        (knots N (fun i => min (z i) (z' i)) c) ∧
      Rigid.IsBest f n (Gap.knots D X') (z' 0, c 0) (z' N, c N)
        (knots N (fun i => max (z i) (z' i)) c) ∧
      ∀ i < N, ¬ ((z i < z' i ∧ z' (i + 1) < z (i + 1)) ∨
        (z' i < z i ∧ z (i + 1) < z' (i + 1))) := by
  have hX := fun i => (P.move i).le
  obtain ⟨o, -, -, m⟩ := isSeg_knots.1 P.left.1
  obtain ⟨o', -, -, m'⟩ := isSeg_knots.1 P.right.1
  have p : IsSeg (Gap.knots D X) (z 0, c 0) (z N, c N) (knots N (fun i => min (z i) (z' i)) c) := by
    refine isSeg_knots.2 ⟨fun i hi => ⟨min_lt_min (o i hi).1 (o' i hi).1, (o i hi).2⟩,
      by simp only [min_eq_left P.first.le], by simp only [min_eq_left P.last.le], fun i hi => ?_⟩
    rcases le_total (z i) (z' i) with hz | hz
    · simpa only [min_eq_left hz] using m i hi
    · simp only [min_eq_right hz]
      exact ⟨(m' i hi).1, (FreeCuts.below_mono X hz).trans (m i hi).2.1,
        (m' i hi).2.2.trans (UniqueKnots.upto_anti hX _)⟩
  have p' : IsSeg (Gap.knots D X') (z' 0, c 0) (z' N, c N)
      (knots N (fun i => max (z i) (z' i)) c) := by
    refine isSeg_knots.2 ⟨fun i hi => ⟨max_lt_max (o i hi).1 (o' i hi).1, (o i hi).2⟩,
      by simp only [max_eq_right P.first.le], by simp only [max_eq_right P.last.le], fun i hi => ?_⟩
    rcases le_total (z i) (z' i) with hz | hz
    · simpa only [max_eq_right hz] using m' i hi
    · simp only [max_eq_left hz]
      exact ⟨(m i hi).1, (UniqueKnots.below_anti hX _).trans (m i hi).2.1,
        (m' i hi).2.2.trans (UniqueKnots.upto_mono X' hz)⟩
  have a := P.left.2 _ p
  have a' := P.right.2 _ p'
  have B := fun i hi => UniqueKnots.exchange_bin hf (o i hi).1 (o' i hi).1 (P.high i hi)
    (P.high' i hi)
  have le : loss f n (knots N (fun i => min (z i) (z' i)) c) +
      loss f n (knots N (fun i => max (z i) (z' i)) c) ≤
      loss f n (knots N z c) + loss f n (knots N z' c) := by
    simp only [UniqueKnots.loss_knots, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => (B i (Finset.mem_range.1 hi)).1
  refine ⟨⟨p, fun s hs => ?_⟩, ⟨p', fun s hs => ?_⟩, fun i hi hc => ?_⟩
  · linarith [P.left.2 s hs]
  · linarith [P.right.2 s hs]
  have lt : loss f n (knots N (fun i => min (z i) (z' i)) c) +
      loss f n (knots N (fun i => max (z i) (z' i)) c) <
      loss f n (knots N z c) + loss f n (knots N z' c) := by
    simp only [UniqueKnots.loss_knots, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i hi => (B i (Finset.mem_range.1 hi)).1)
      ⟨i, Finset.mem_range.2 hi, (B i hi).2 hc⟩
  linarith

/-- Close to `x` on the left, all observations on the left of `x` are on the left of `t`. -/
theorem upto_near (X : Fin n → ℝ) (x : ℝ) : ∀ᶠ t in 𝓝[<] x, below X x ≤ upto X t := by
  have : ∀ᶠ t in 𝓝[<] x, ∀ i, X i < x → X i ≤ t := by
    refine eventually_all.2 fun i => ?_
    by_cases h : X i < x
    · filter_upwards [Ioo_mem_nhdsLT h] with t ht _ using ht.1.le
    · exact .of_forall fun _ h' => absurd h' h
  filter_upwards [this] with t ht
  exact Finset.card_le_card fun i => by simpa using ht i

theorem below_near (X : Fin n → ℝ) (x : ℝ) : ∀ᶠ t in 𝓝[>] x, below X t ≤ upto X x := by
  have : ∀ᶠ t in 𝓝[>] x, ∀ i, X i < t → X i ≤ x := by
    refine eventually_all.2 fun i => ?_
    by_cases h : X i ≤ x
    · exact .of_forall fun _ _ => h
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 h)] with t ht h' using absurd h' ht.2.le.not_gt
  filter_upwards [this] with t ht
  exact Finset.card_le_card fun i => by simpa using ht i

/-- **All knots move strictly to the right.** -/
theorem Two.lt (hf : Density f) (hn : 0 < n) (hD : D.OrdConnected) (hc : ContinuousOn f D)
    (P : Two f D ω X X' N z z' c) : ∀ i ≤ N, z i < z' i := by
  classical
  by_contra! hex
  have hi := hf.integrable
  -- the first knot that does not move to the right
  obtain ⟨⟨iN, hle⟩, hmin⟩ := Nat.find_spec hex, fun m => Nat.find_min hex (m := m)
  set i₀ := Nat.find hex
  have i0 : i₀ ≠ 0 := fun h => absurd P.first (by rw [h] at hle; exact hle.not_gt)
  have iN' : i₀ ≠ N := fun h => absurd P.last (by rw [h] at hle; exact hle.not_gt)
  obtain ⟨i, e⟩ := Nat.exists_eq_succ_of_ne_zero i0
  rw [e] at hle iN iN' hmin
  simp only [Nat.succ_eq_add_one] at hle iN iN' hmin
  have hiN : i + 1 < N := lt_of_le_of_ne iN iN'
  have l0 : z i < z' i := by
    by_contra! h; exact hmin i (by omega) ⟨by omega, h⟩
  obtain ⟨o, -, -, m⟩ := isSeg_knots.1 P.left.1
  obtain ⟨o', -, -, m'⟩ := isSeg_knots.1 P.right.1
  obtain ⟨S, S', nc⟩ := P.exchange hi
  have ex : z (i + 1) = z' (i + 1) := by
    refine le_antisymm (not_lt.1 fun h => nc i (by omega) (.inl ⟨l0, h⟩)) hle
  set x := z (i + 1) with hx
  -- the knot is inside of `D`
  have xD : x ∈ interior D := interior_maximal (Ioo_subset_Icc_self.trans
    (hD.out (m i (by omega)).1 (m (i + 2) (by omega)).1)) isOpen_Ioo
    ⟨(o i (by omega)).1, (o (i + 1) hiN).1⟩
  have near : ∀ᶠ t in 𝓝 x, t ∈ interior D := isOpen_interior.mem_nhds xD
  have cx : ContinuousAt f x := hc.continuousAt (mem_interior_iff_mem_nhds.1 xD)
  -- the count of the knot
  have c1 : c (i + 1) = below X x := by
    refine le_antisymm (((m' (i + 1) iN).2.2.trans ?_)) (m (i + 1) iN).2.1
    rw [← ex]
    exact Finset.card_le_card fun j => by simpa using fun h => (P.move j).trans_le h
  have c2 : upto X' x ≤ c (i + 1) := by
    rw [c1]
    exact Finset.card_le_card fun j => by simpa using fun h => (P.move j).trans_le h
  obtain ⟨u, v, es⟩ := UniqueKnots.split_three (z := fun i => min (z i) (z' i)) (c := c) hiN
  obtain ⟨u', v', es'⟩ := UniqueKnots.split_three (z := fun i => max (z i) (z' i)) (c := c) hiN
  rw [es] at S
  rw [es'] at S'
  simp only [← ex, ← hx, min_self, max_self, min_eq_left l0.le, max_eq_right l0.le] at S S'
  have r0 : x < z' (i + 2) := by rw [ex]; exact (o' (i + 1) hiN).1
  have r1 : x < min (z (i + 2)) (z' (i + 2)) := lt_min (o (i + 1) hiN).1 r0
  have r2 : x < max (z (i + 2)) (z' (i + 2)) := (o (i + 1) hiN).1.trans_le (le_max_left _ _)
  have q1 : z i < x := (o i (by omega)).1
  have q2 : z' i < x := by rw [ex]; exact (o' i (by omega)).1
  have d1 := seg_deriv hf hn cx (FreeCuts.Notch.chain_iff.1 S.1.chain)
  have d2 := seg_deriv hf hn cx (FreeCuts.Notch.chain_iff.1 S'.1.chain)
  simp only at d1 d2
  -- the forces in the two lists
  have f1 := le_of_not_gt fun h => by
    obtain ⟨t, h1, h2, h3, h4⟩ := ((Rigid.lt_left d1 h).and ((upto_near X x).and
      ((near.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT q1)))).exists
    refine absurd h1 (seg_move S (t := t) h4.1 (h4.2.trans r1)
      ⟨interior_subset (s := D) h3, ?_, ?_⟩).not_gt
    · exact (FreeCuts.below_mono X h4.2.le).trans c1.ge
    · exact c1.le.trans h2
  have f2 := le_of_not_gt fun h => by
    obtain ⟨t, h1, h2, h3, h4⟩ := ((Rigid.lt_right d2 h).and ((below_near X' x).and
      ((near.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT r2)))).exists
    refine absurd h1 (seg_move S' (t := t) (q2.trans h4.1) h4.2
      ⟨interior_subset (s := D) h3, ?_, ?_⟩).not_gt
    · exact h2.trans c2
    · refine (m' (i + 1) iN).2.2.trans ?_
      rw [← ex]; exact UniqueKnots.upto_mono X' h4.1.le
  -- the force gets smaller if the neighbours move to the right
  have g1 := UniqueKnots.edge_left hi l0 q2 (P.high i (by omega))
  have g2 : edge f n (x, c (i + 1)) (max (z (i + 2)) (z' (i + 2)), c (i + 2)) x ≤
      edge f n (x, c (i + 1)) (min (z (i + 2)) (z' (i + 2)), c (i + 2)) x := by
    have k1 := P.high (i + 1) hiN
    have k2 := P.high' (i + 1) hiN
    rw [← ex] at k2
    rcases lt_trichotomy (z (i + 2)) (z' (i + 2)) with h | h | h
    · rw [max_eq_right h.le, min_eq_left h.le]
      exact (UniqueKnots.edge_right hi (o (i + 1) hiN).1 h k2).le
    · rw [h, max_self, min_self]
    · rw [max_eq_left h.le, min_eq_right h.le]
      exact (UniqueKnots.edge_right hi r0 h k1).le
  linarith

end OneCount
