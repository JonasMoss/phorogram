module

public import LinearZero.RampForce
public import LinearZero.RampBin
public import FreeCuts.WiggleLaw

/-!
# No ties for `2x`: the proof

Take two best histograms and their last common knot `z` in front of 1. Between `z` and 1 no knot is
common, so there are no forces (`Rigid.common_knots`), and `edge - 4 (count / n)` is constant in
both. If `z > 0`, the two values of `edge` on the right of `z` are the same (`equal_edge`). If
`z = 0`, the first bins of both histograms are empty (`first_empty`), and both values are 0. So the
values of `edge` at 1 are the same, and the last bins are the same (`same_bin`). Their left end is a
common knot, where the values on the left are the same by `equal_edge`. Continue in this way to the
left, until no observations are left (`agree_left`).
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace LinearZero
open FreeCuts Rigid OneFunction

variable {n : ℕ} {X : Fin n → ℝ} {a b p q z g : Knot} {s s' u v u' v' : List Knot}

/-- The conclusion of `equal_edge` for one sample. -/
def EqualEdges (X : Fin n → ℝ) : Prop := ∀ u p z q v u' p' q' v',
  IsOptimal ramp X (u ++ p :: z :: q :: v) → IsOptimal ramp X (u' ++ p' :: z :: q' :: v') →
    edge ramp n p z z.1 = edge ramp n p' z z.1 ∧ edge ramp n z q z.1 = edge ramp n z q' z.1

/-! ## From right to left -/

/-- The part of a partition in front of a knot with a positive count is not empty. -/
theorem front (h : IsPartition X (u ++ q :: v)) (hq : 0 < q.2) : ∃ w a, u = w ++ [a] := by
  rcases List.eq_nil_or_concat u with rfl | ⟨w, a, e⟩
  · have := h.first
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
    rw [this] at hq
    exact absurd hq (lt_irrefl _)
  · exact ⟨w, a, by simpa using e⟩

/-- Two best histograms agree on the left of a common knot, up to a knot without observations on
its left. -/
theorem agree_left (hn : 0 < n) (hE : EqualEdges X) (u : List Knot) :
    ∀ (q : Knot) (v u' v' : List Knot), IsOptimal ramp X (u ++ q :: v) →
      IsOptimal ramp X (u' ++ q :: v') →
      (∀ w a w' b, u = w ++ [a] → u' = w' ++ [b] →
        edge ramp n a q q.1 = edge ramp n b q q.1) →
      ∃ e e' g t, u ++ [q] = e ++ g :: t ∧ u' ++ [q] = e' ++ g :: t ∧ g.2 = 0 := by
  induction u using List.reverseRecOn with
  | nil =>
    intro q v u' v' h h' _
    refine ⟨[], u', q, [], rfl, rfl, ?_⟩
    by_contra hq
    obtain ⟨w, a, e⟩ := front h.1 (Nat.pos_of_ne_zero hq)
    simp at e
  | append_singleton w a ih =>
    intro q v u' v' h h' he
    rcases Nat.eq_zero_or_pos q.2 with hq | hq
    · exact ⟨w ++ [a], u', q, [], rfl, rfl, hq⟩
    obtain ⟨w', b, rfl⟩ := front h'.1 hq
    have h1 : IsOptimal ramp X (w ++ a :: q :: v) := by simpa using h
    have h2 : IsOptimal ramp X (w' ++ b :: q :: v') := by simpa using h'
    obtain rfl := same_bin hn h1 h2 hq (he _ _ _ _ rfl rfl)
    obtain ⟨e, e', g, t, e1, e2, hg⟩ := ih a (q :: v) w' (q :: v') h1 h2
      fun w1 c w2 d e1 e2 => by
        subst e1 e2
        exact (hE w1 c a q v w2 d q v' (by simpa using h1) (by simpa using h2)).1
    exact ⟨e, e', g, t ++ [q], by simp [e1], by simp [e2], hg⟩

/-! ## The last bins -/

/-- The values of `edge` at 1 are the same for two best histograms. -/
theorem last_edge (hn : 0 < n) (hX : ∀ i, 0 < X i) (hE : EqualEdges X)
    (hF : ∀ s s', IsOptimal ramp X s → IsOptimal ramp X s' →
      ∀ u p z q v, s = u ++ p :: z :: q :: v → force ramp n p z q ≠ 0 → z ∈ s')
    (h : IsOptimal ramp X (u ++ [a, (1, n)])) (h' : IsOptimal ramp X (u' ++ [b, (1, n)])) :
    edge ramp n a (1, n) 1 = edge ramp n b (1, n) 1 := by
  set s := u ++ [a, (1, n)] with es
  set s' := u' ++ [b, (1, n)] with es'
  have start {s : List Knot} (h : IsOptimal ramp X s) : ((0, 0) : Knot) ∈ s :=
    List.mem_of_head? h.1.first
  have stop {s : List Knot} (h : IsOptimal ramp X s) : ((1, n) : Knot) ∈ s :=
    List.mem_of_getLast? h.1.last
  -- the last common knot in front of 1
  obtain ⟨z, hz, hm⟩ := (s.toFinset.filter fun z => z ∈ s' ∧ z.1 < 1).exists_max_image Prod.fst
    ⟨(0, 0), by simp [start h, start h']⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hz hm
  obtain ⟨hz, hz', z1⟩ := hz
  -- one histogram, from `z` to 1
  have part {s s' : List Knot} (h : IsOptimal ramp X s) (h' : IsOptimal ramp X s') (hz : z ∈ s)
      (hm : ∀ y ∈ s, y ∈ s' → y.1 < 1 → y.1 ≤ z.1) {u : List Knot} {a : Knot}
      (es : s = u ++ [a, (1, n)]) : ∃ w q v, s = w ++ z :: q :: v ∧
        Stationary ramp n (z :: q :: v) ∧ edge ramp n a (1, n) 1 =
          edge ramp n z q z.1 - 4 * ((z.2 : ℝ) / n) + 4 * ((n : ℝ) / n) := by
    obtain ⟨w, m, t, e⟩ := Notch.exists_split h.1 hz (stop h) z1
    obtain ⟨-, -, hin, hout⟩ := Notch.places (e ▸ h.1)
    obtain rfl : t = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy =>
      (hout y hy).not_ge (h.1.mem_Icc y (by rw [e]; simp [hy])).2
    have hst : Stationary ramp n (z :: (m ++ [(1, n)])) := by
      intro c x y r d ec
      by_contra hf
      have hs := hF s s' h h' (w ++ c) x y r d (by rw [e, ec]; simp) hf
      have hp := Notch.pairwise h.1
      rw [e, ec] at hp
      have o1 : y.1 < 1 := (inner_mem (u := w ++ c) (v := d) (by
        have := h.1; rw [e, ec] at this; simpa using this)).2
      have o2 : z.1 < y.1 := by
        have hp := (List.pairwise_append.1 hp).2.1
        rw [← ec, List.pairwise_cons] at hp
        refine (hp.1 y ?_).1
        cases c with
        | nil => simp only [List.nil_append, List.cons.injEq] at ec; rw [ec.2]; simp
        | cons c0 c => simp only [List.cons_append, List.cons.injEq] at ec; rw [ec.2]; simp
      exact (hm y (by rw [e, ec]; simp) hs o1).not_gt o2
    -- the last bin of the part is the last bin
    obtain ⟨c, ec⟩ : ∃ c, z :: (m ++ [(1, n)]) = c ++ [a, (1, n)] := by
      have e1 : w ++ (z :: m) = u ++ [a] := by
        have : (w ++ (z :: m)) ++ [((1, n) : Knot)] = (u ++ [a]) ++ [(1, n)] := by
          rw [show (u ++ [a]) ++ [((1, n) : Knot)] = u ++ [a, (1, n)] by simp, ← es, e]; simp
        exact List.append_cancel_right this
      obtain ⟨c, x, ec⟩ : ∃ c x, z :: m = c ++ [x] := by
        rcases List.eq_nil_or_concat (z :: m) with h | ⟨c, x, h⟩
        · simp at h
        · exact ⟨c, x, by simpa using h⟩
      rw [ec, ← List.append_assoc] at e1
      have := (List.append_inj' e1 rfl).2
      simp only [List.cons.injEq, and_true] at this
      exact ⟨c, by rw [← List.cons_append, ec, this]; simp⟩
    obtain ⟨q, v, eq⟩ : ∃ q v, m ++ [((1, n) : Knot)] = q :: v := by
      cases m with
      | nil => exact ⟨_, _, rfl⟩
      | cons q m => exact ⟨q, _, rfl⟩
    rw [eq] at e hst ec
    have := carry (u := w) hn (e ▸ h.1) hst ec
    exact ⟨w, q, v, e, hst, by dsimp only at this; linarith⟩
  obtain ⟨w, q, v, e, st, l⟩ := part h h' hz (fun y a b c => hm y ⟨a, b, c⟩) es
  obtain ⟨w', q', v', e', st', l'⟩ := part h' h hz' (fun y a b c => hm y ⟨b, a, c⟩) es'
  rw [l, l']
  suffices edge ramp n z q z.1 = edge ramp n z q' z.1 by rw [this]
  rw [e] at h
  rw [e'] at h'
  -- `z` is an inner knot, or the first knot
  have first {w v : List Knot} (h : IsPartition X (w ++ z :: v)) (hw : w = []) : z = (0, 0) := by
    subst hw; simpa using h.first
  have later {w v : List Knot} (h : IsPartition X (w ++ z :: v)) (hw : w ≠ []) : 0 < z.1 := by
    cases w with
    | nil => exact absurd rfl hw
    | cons c w =>
      have h0 := h.first
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
      have := ((List.pairwise_cons.1 (Notch.pairwise h)).1 z (by simp)).1
      rwa [h0] at this
  by_cases hw : w = []
  · have z0 := first h.1 hw
    have hw' : w' = [] := by
      by_contra hw'
      have := later h'.1 hw'
      rw [z0] at this
      exact lt_irrefl _ this
    subst hw hw' z0
    rw [edge, edge, height_empty (first_empty hn hX h st).symm,
      height_empty (first_empty hn hX h' st').symm]
    ring
  · have hw' : w' ≠ [] := fun hw' => by
      have := later h.1 hw
      rw [first h'.1 hw'] at this
      exact lt_irrefl _ this
    obtain ⟨c, x, ec⟩ := (List.eq_nil_or_concat w).resolve_left hw
    obtain ⟨c', x', ec'⟩ := (List.eq_nil_or_concat w').resolve_left hw'
    subst ec ec'
    exact (hE c x z q v c' x' q' v' (by simpa using h) (by simpa using h')).2

/-! ## Empty parts -/

/-- In front of `g`, where no observations are, the histogram is 0. -/
theorem histogram_front (hg : g.2 = 0) (t : List Knot) : ∀ e : List Knot,
    (e ++ g :: t).IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) → ∀ x,
      histogram n (e ++ g :: t) x = histogram n (g :: t) x
  | [], _, _ => rfl
  | a :: e, h, x => by
    have ih := histogram_front hg t e h.tail x
    have ha := (List.pairwise_cons.1 (Notch.chain_iff.1 h)).1 g (by simp)
    obtain ⟨b, w, eb⟩ : ∃ b w, e ++ g :: t = b :: w := by cases e <;> simp
    have hb : b.2 ≤ g.2 := by
      cases e with
      | nil => simp only [List.nil_append, List.cons.injEq] at eb; rw [eb.1]
      | cons c e =>
        simp only [List.cons_append, List.cons.injEq] at eb
        rw [← eb.1]
        exact ((List.pairwise_cons.1 (Notch.chain_iff.1 h.tail)).1 g (by simp)).2
    have b1 : b.1 ≤ g.1 := by
      cases e with
      | nil => simp only [List.nil_append, List.cons.injEq] at eb; rw [eb.1]
      | cons c e =>
        simp only [List.cons_append, List.cons.injEq] at eb
        rw [← eb.1]
        exact ((List.pairwise_cons.1 (Notch.chain_iff.1 h.tail)).1 g (by simp)).1.le
    rw [List.cons_append, eb, histogram, ← eb, ih]
    split_ifs with hx
    · rw [height_empty (by have := ha.2; omega)]
      have zero : ∀ (t : List Knot) (g : Knot), (g :: t).IsChain
          (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) → x < g.1 → histogram n (g :: t) x = 0 := by
        intro t
        induction t with
        | nil => intro g _ _; rfl
        | cons c t ih =>
          intro g hc hx
          rw [histogram, ite_eq_right fun k => absurd hx (not_lt.2 k.1)]
          exact ih c hc.tail (hx.trans (List.isChain_cons_cons.1 hc).1.1)
      exact (zero t g (List.isChain_append.1 h).2.1 (hx.2.trans_le b1)).symm
    · rfl

/-- In front of `g`, where no observations are, no bin is occupied. -/
theorem bins_front (hg : g.2 = 0) (t : List Knot) : ∀ e : List Knot,
    (e ++ g :: t).IsChain (fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) →
      bins (e ++ g :: t) = bins (g :: t)
  | [], _ => rfl
  | a :: e, h => by
    have ih := bins_front hg t e h.tail
    obtain ⟨b, w, eb⟩ : ∃ b w, e ++ g :: t = b :: w := by cases e <;> simp
    have hb : b.2 ≤ g.2 := by
      cases e with
      | nil => simp only [List.nil_append, List.cons.injEq] at eb; rw [eb.1]
      | cons c e =>
        simp only [List.cons_append, List.cons.injEq] at eb
        rw [← eb.1]
        exact ((List.pairwise_cons.1 (Notch.chain_iff.1 h.tail)).1 g (by simp)).2
    rw [List.cons_append, eb, bins, ← eb, ih, ite_eq_right (by omega), zero_add]

/-! ## The theorem -/

/-- **No ties for `2x`.** For every `n`, almost surely all best histograms are the same function and
have the same number of occupied bins. -/
theorem ramp_unique : RampUnique := by
  intro n
  filter_upwards [ramp_density.sample_ae n, equal_edge ramp_density ramp_continuousOn n,
    common_knots ramp ramp_density ramp_continuousOn n] with X hX hE hF
  have key : ∀ s s', IsOptimal ramp X s → IsOptimal ramp X s' →
      histogram n s = histogram n s' ∧ bins s = bins s' := by
    intro s s' h h'
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 h.1.last
    obtain ⟨u', rfl⟩ := List.getLast?_eq_some_iff.1 h'.1.last
    obtain ⟨e, e', g, t, e1, e2, hg⟩ : ∃ e e' g t, u ++ [((1, n) : Knot)] = e ++ g :: t ∧
        u' ++ [((1, n) : Knot)] = e' ++ g :: t ∧ g.2 = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨u, u', (1, 0), [], rfl, rfl, rfl⟩
      refine agree_left hn hE u (1, n) [] u' [] h h' fun w a w' b ea eb => ?_
      subst ea eb
      exact last_edge (u := w) (u' := w') hn (fun i => (hX.1 i).1) hE hF
        (by simpa using h) (by simpa using h')
    have c1 := h.1.chain
    have c2 := h'.1.chain
    rw [e1] at c1 ⊢
    rw [e2] at c2 ⊢
    exact ⟨funext fun x => (histogram_front hg t e c1 x).trans (histogram_front hg t e' c2 x).symm,
      (bins_front hg t e c1).trans (bins_front hg t e' c2).symm⟩
  refine ⟨fun s s' h h' => (key s s' h h').1, ?_⟩
  by_cases hs : ∃ s, IsOptimal ramp X s
  · obtain ⟨s, h⟩ := hs
    obtain ⟨s1, h1, b1⟩ := h.exists_mMin
    obtain ⟨s2, h2, b2⟩ := h.exists_mMax
    rw [← b1, ← b2]
    exact (key s1 s2 h1 h2).2
  · have : {m | ∃ s, IsOptimal ramp X s ∧ bins s = m} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun m ⟨s, h, _⟩ => hs ⟨s, h⟩
    simp [mMin, mMax, this]

end LinearZero
