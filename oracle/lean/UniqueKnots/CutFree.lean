module

public import UniqueKnots.CutNull
public import UniqueKnots.CutPair
public import UniqueKnots.CutSign

/-!
# No free cut at a turning point (Lemma F)

Let a best histogram have high bins, a knot at an observation inside of (0,1), and a free cut in a
bin with one turning point. The samples with such a histogram are a null set. Proof: sort them by
the counts of the knots, the observations at the knots, the bin, and the count of the free cut.
These are countably many cases. If there were two samples `X`, `X'` in the same case with
`X i < X' i` for all `i`, then all inner knots of the two histograms would move strictly to the
right (`Pair.all_move`). This destroys the balance (`Peak.balance_moves`). So `null_of_no_shift`
applies.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace UniqueKnots
open FreeCuts Rigid

variable {n : ℕ} {X X' : Fin n → ℝ} {f g : ℝ → ℝ} {ω t₀ : ℝ}

open Classical in
/-- The observation at the place `t`, if there is one. -/
def tag (X : Fin n → ℝ) (t : ℝ) : Option (Fin n) :=
  if h : ∃ i, X i = t then some h.choose else none

theorem tag_cases {t t' : ℝ} (h : tag X t = tag X' t') :
    (∃ k, X k = t ∧ X' k = t') ∨ (∀ k, X k ≠ t) ∧ ∀ k, X' k ≠ t' := by
  unfold tag at h
  split_ifs at h with h1 h2 h2
  · have e := Option.some.inj h
    exact .inl ⟨h1.choose, h1.choose_spec, by rw [e]; exact h2.choose_spec⟩
  · push Not at h1 h2; exact .inr ⟨h1, h2⟩

/-- The share of the observations of the bin `(p, q)` that lie to the left of a cut with the
count `d`. -/
def share (p q : Knot) (d : ℕ) : ℝ := ((d : ℝ) - p.2) / ((q.2 : ℝ) - p.2)

/-- `s` is a best histogram with high bins, a knot at an observation in (0,1), and a free cut in a
bin in which `g` has its maximum at `t₀`. -/
structure FreePeak (f g : ℝ → ℝ) (ω t₀ : ℝ) (X : Fin n → ℝ) (s : List Knot) : Prop where
  best : IsOptimal f X s
  high : ∀ u p q v, s = u ++ p :: q :: v → High f n ω p q
  fixed : ∃ k ∈ s, k.1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ i, X i = k.1
  cut : ∃ u p q v d, s = u ++ p :: q :: v ∧ p.2 < d ∧ d < q.2 ∧ Peak g p.1 t₀ q.1 ∧
    t₀ ∈ Ioo p.1 q.1 ∧ bal g (share p q d) p.1 q.1 = 0

/-- The samples of one case: the knots have the counts `c` and the observations `o`, and the free
cut with the count `d` is in the bin number `j`. -/
def Case (n : ℕ) (f g : ℝ → ℝ) (ω t₀ : ℝ) (N : ℕ) (c : List ℕ) (o : List (Option (Fin n)))
    (j d m : ℕ) : Set (Fin n → ℝ) :=
  {X | ∃ z : ℕ → ℝ, IsOptimal f X (knots N z fun i => c.getD i 0) ∧
    (∀ i < N, High f n ω (z i, c.getD i 0) (z (i + 1), c.getD (i + 1) 0)) ∧
    (∀ i ≤ N, tag X (z i) = o.getD i none) ∧
    (0 < m ∧ m < N ∧ ∃ i, X i = z m) ∧
    j < N ∧ c.getD j 0 < d ∧ d < c.getD (j + 1) 0 ∧ Peak g (z j) t₀ (z (j + 1)) ∧
    t₀ ∈ Ioo (z j) (z (j + 1)) ∧
    bal g (share (z j, c.getD j 0) (z (j + 1), c.getD (j + 1) 0) d) (z j) (z (j + 1)) = 0}

/-- **One case is a null set.** -/
theorem case_null (hf : IsDensity f) (hc : ContinuousOn f (Ioo 0 1)) (hg : Continuous g) (N : ℕ)
    (c : List ℕ) (o : List (Option (Fin n))) (j d m : ℕ) :
    volume (Case n f g ω t₀ N c o j d m) = 0 := by
  refine null_of_no_shift ?_
  rintro X ⟨z, h1, h2, h3, ⟨m0, mN, i, hi⟩, hj, c1, c2, k1, k2, k3⟩ X'
    ⟨z', h1', h2', h3', -, -, -, -, k1', k2', k3'⟩ hX
  have P : Pair f ω X X' N z z' fun i => c.getD i 0 := ⟨fun i => (hX i).le, h1, h1', h2, h2'⟩
  have T : ∀ i ≤ N, (∃ k, X k = z i ∧ X' k = z' i) ∨ (∀ k, X k ≠ z i) ∧ ∀ k, X' k ≠ z' i :=
    fun i hi => tag_cases ((h3 i hi).trans (h3' i hi).symm)
  have hm : z m < z' m := by
    rcases T m mN.le with ⟨k, a, b⟩ | ⟨a, -⟩
    · rw [← a, ← b]; exact hX k
    · exact (a i hi).elim
  have mv := P.all_move hf hc hX T mN hm
  have e := (isPartition_knots.1 h1.1).2
  have e' := (isPartition_knots.1 h1'.1).2
  have a1 : z j ≤ z' j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [e.1.1, e'.1.1]
    · exact (mv j h hj).le
  have a2 : z (j + 1) ≤ z' (j + 1) := by
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with h | h
    · rw [show j + 1 = N from h, e.2.1.1, e'.2.1.1]
    · exact (mv (j + 1) j.succ_pos h).le
  have a3 : z j < z' j ∨ z (j + 1) < z' (j + 1) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact .inr (mv 1 one_pos (by omega))
    · exact .inl (mv j h hj)
  have q1 : (0 : ℝ) < d - c.getD j 0 := sub_pos.2 (by exact_mod_cast c1)
  have q2 : (0 : ℝ) < c.getD (j + 1) 0 - d := sub_pos.2 (by exact_mod_cast c2)
  exact Peak.balance_moves hg a1 a2 a3 ⟨k1.1, k1'.2⟩ k2'.1 k2.2
    (div_pos q1 (by simp only; linarith)) ((div_lt_one (by simp only; linarith)).2
      (by simp only; linarith)) k3 k3'

/-- **Lemma F.** Almost surely no best histogram with high bins and with a knot at an observation
has a free cut in a bin with the turning point `t₀`. -/
theorem freePeak_null (hf : IsDensity f) (hc : ContinuousOn f (Ioo 0 1)) (hg : Continuous g) :
    volume {X : Fin n → ℝ | ∃ s, FreePeak f g ω t₀ X s} = 0 := by
  refine measure_mono_null (t := ⋃ a : ℕ × List ℕ × List (Option (Fin n)) × ℕ × ℕ × ℕ,
    Case n f g ω t₀ a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) ?_
    (measure_iUnion_null fun a => case_null hf hc hg _ _ _ _ _ _)
  rintro X ⟨s, h, hh, ⟨k, hk, k01, hki⟩, u, p, q, v, d, e, c1, c2, hP, ht, hb⟩
  have hl : s.length = s.length - 1 + 1 := by rw [e]; simp; omega
  set N := s.length - 1 with hN
  let z : ℕ → ℝ := fun i => (s.getD i (0, 0)).1
  let c : List ℕ := s.map Prod.snd
  have ec (i : ℕ) : c.getD i 0 = (s.getD i (0, 0)).2 := List.getD_map (d := ((0, 0) : Knot)) ..
  have es : s = knots N z fun i => c.getD i 0 := by
    simp only [ec]; exact knots_of_list hl
  obtain ⟨m, mN, hm⟩ := mem_knots.1 (es ▸ hk)
  have ends := (isPartition_knots.1 (es ▸ h).1).2
  have ep : s.getD u.length (0, 0) = p := by rw [e]; simp
  have eq : s.getD (u.length + 1) (0, 0) = q := by
    rw [e, List.getD_append_right _ _ _ _ (by omega)]; simp
  have hj : u.length < N := by rw [hN, e]; simp
  refine mem_iUnion.2 ⟨(N, c, s.map fun k => tag X k.1, u.length, d, m), z, es ▸ h,
    fun i hi => ?_, fun i hi => ?_, ⟨?_, ?_, ?_⟩, hj, ?_⟩
  · obtain ⟨u', v', e'⟩ := split_two (z := z) (c := fun i => c.getD i 0) hi
    exact hh u' _ _ v' (es.trans e')
  · have : i < s.length := by omega
    simp [z, List.getElem?_eq_getElem this]
  · rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [← hm] at k01; exact absurd ends.1.1 k01.1.ne'
    · exact h
  · refine lt_of_le_of_ne mN fun h => ?_
    rw [← hm] at k01
    dsimp only at h
    rw [h] at k01; exact absurd ends.2.1.1 k01.2.ne
  · rw [← hm] at hki; exact hki
  · simp only [ec, z, ep, eq]
    exact ⟨c1, c2, hP, ht, hb⟩

end UniqueKnots
