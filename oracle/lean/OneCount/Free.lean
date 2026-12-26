module

public import OneCount.Shift
public import UniqueKnots.CutNull
public import UniqueKnots.CutSign

/-!
# A free cut around a turning point is a null event

This is Lemma F for a part of a best core between two knots at observations (`free_null`). Sort the
samples by the counts of the knots, the two observations at the ends, and the number of the free
cut. These are countably many cases. Let `X` and `X'` be two samples of one case with `X i < X' i`
for all `i`. Then all knots of the part move strictly to the right (`Two.lt`). For the free cut the
balance is zero in both samples, which contradicts `Peak.balance_moves`. So each case is a null set.
-/

open MeasureTheory Set TameBins
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot below upto height mean)
open UniqueKnots (High knots mem_knots bal Peak)

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ} {D : Set ℝ} {p k q : Knot} {ω A B t : ℝ}

/-- The share of the observations between `p` and `q` on the left of the count `d`. -/
def share (a d b : ℕ) : ℝ := ((d : ℝ) - a) / ((b : ℝ) - a)

theorem share_mem {a d b : ℕ} (h1 : a < d) (h2 : d < b) : share a d b ∈ Ioo 0 1 := by
  have q1 : (0 : ℝ) < d - a := sub_pos.2 (by exact_mod_cast h1)
  have q2 : (0 : ℝ) < b - d := sub_pos.2 (by exact_mod_cast h2)
  exact ⟨div_pos q1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Two bins with the same height and the same mean of `f` have the balance zero. -/
theorem bal_zero (hn : 0 < n) (h1 : p.1 < k.1) (h2 : k.1 < q.1) (c1 : p.2 < k.2) (c2 : k.2 < q.2)
    (hh : height n p k = height n k q) (hm : mean f p k = mean f k q) :
    bal f (share p.2 k.2 q.2) p.1 q.1 = 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have l1 := sub_pos.2 h1
  have l2 := sub_pos.2 h2
  have d1 : (0 : ℝ) < k.2 - p.2 := sub_pos.2 (by exact_mod_cast c1)
  have d2 : (0 : ℝ) < q.2 - k.2 := sub_pos.2 (by exact_mod_cast c2)
  have d3 : (0 : ℝ) < q.2 - p.2 := by linarith
  have e1 : ((k.2 : ℝ) - p.2) * (q.1 - k.1) = (q.2 - k.2) * (k.1 - p.1) := by
    rw [height, height, div_eq_div_iff (by positivity) (by positivity)] at hh
    exact mul_left_cancel₀ n0.ne' (by linarith)
  have e2 : (∫ x in p.1..k.1, f x) * (q.1 - k.1) = (∫ x in k.1..q.1, f x) * (k.1 - p.1) := by
    rwa [mean, mean, div_eq_div_iff l1.ne' l2.ne'] at hm
  have e3 : (1 - share p.2 k.2 q.2) * p.1 + share p.2 k.2 q.2 * q.1 = k.1 := by
    unfold share
    field_simp
    linarith
  rw [bal, e3]
  unfold share
  generalize (∫ x in p.1..k.1, f x) = I at *
  generalize (∫ x in k.1..q.1, f x) = J at *
  have e4 : ((q.2 : ℝ) - k.2) * I = (k.2 - p.2) * J := by
    refine mul_right_cancel₀ (mul_pos l1 l2).ne' ?_
    linear_combination ((q.2 : ℝ) - k.2) * (k.1 - p.1) * e2 - J * (k.1 - p.1) * e1
  field_simp
  linear_combination e4

/-- The balance depends only on the values between the ends. -/
theorem bal_congr {s a b : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, f x = g x) : bal f s a b = bal g s a b := by
  have k1 : a ≤ (1 - s) * a + s * b := by nlinarith
  have k2 : (1 - s) * a + s * b ≤ b := by nlinarith
  rw [bal, bal, intervalIntegral.integral_congr (g := g), intervalIntegral.integral_congr
    (a := (1 - s) * a + s * b) (g := g)]
  · intro x hx
    rw [uIcc_of_le k2] at hx
    exact h x ⟨k1.trans hx.1, hx.2⟩
  · intro x hx
    rw [uIcc_of_le k1] at hx
    exact h x ⟨hx.1, hx.2.trans k2⟩

/-- The samples of one case: the knots have the counts `c`, the ends are the observations `a` and
`b`, and the knot number `i + 1` is a free cut around `t`. -/
def Case (f g : ℝ → ℝ) (D : Set ℝ) (ω A B t : ℝ) (N : ℕ) (c : List ℕ) (a b : Fin n) (i : ℕ) :
    Set (Fin n → ℝ) :=
  {X | ∃ z : ℕ → ℝ, Rigid.IsBest f n (Gap.knots D X) (z 0, c.getD 0 0) (z N, c.getD N 0)
      (knots N z fun i => c.getD i 0) ∧
    (∀ i < N, High f n ω (z i, c.getD i 0) (z (i + 1), c.getD (i + 1) 0)) ∧
    X a = z 0 ∧ X b = z N ∧ (∀ i ≤ N, z i ∈ Icc A B) ∧
    i + 1 < N ∧ c.getD i 0 < c.getD (i + 1) 0 ∧ c.getD (i + 1) 0 < c.getD (i + 2) 0 ∧
    t ∈ Ioo (z i) (z (i + 2)) ∧
    bal g (share (c.getD i 0) (c.getD (i + 1) 0) (c.getD (i + 2) 0)) (z i) (z (i + 2)) = 0}

/-- **One case is a null set.** -/
theorem case_null (hf : Density f) (hD : D.OrdConnected) (hc : ContinuousOn f D)
    (hg : Continuous g) (hP : Peak g A t B ∨ Peak (fun x => -g x) A t B) (N : ℕ) (c : List ℕ)
    (a b : Fin n) (i : ℕ) : volume (Case f g D ω A B t N c a b i) = 0 := by
  refine UniqueKnots.null_of_no_shift ?_
  rintro X ⟨z, h1, h2, ha, hb, hI, hi, c1, c2, ht, h0⟩ X'
    ⟨z', h1', h2', ha', hb', hI', -, -, -, ht', h0'⟩ hX
  have P : Two f D ω X X' N z z' fun i => c.getD i 0 :=
    ⟨hX, h1, h1', h2, h2', ha ▸ ha' ▸ hX a, hb ▸ hb' ▸ hX b⟩
  have mv := P.lt hf (Fin.pos a) hD hc
  have m1 := mv i (by omega)
  have m2 := mv (i + 2) (by omega)
  obtain ⟨s0, s1⟩ := share_mem c1 c2
  have sub {h : ℝ → ℝ} (hP : Peak h A t B) : Peak h (z i) t (z' (i + 2)) :=
    ⟨hP.1.mono (Icc_subset_Icc_left (hI i (by omega)).1),
      hP.2.mono (Icc_subset_Icc_right (hI' (i + 2) (by omega)).2)⟩
  rcases hP with hP | hP
  · exact (sub hP).balance_moves hg m1.le m2.le (.inl m1) ht'.1 ht.2 s0 s1 h0 h0'
  · have neg {s a b : ℝ} (h : bal g s a b = 0) : bal (fun x => -g x) s a b = 0 := by
      rw [UniqueKnots.bal_neg, h, neg_zero]
    exact (sub hP).balance_moves hg.neg m1.le m2.le (.inl m1) ht'.1 ht.2 s0 s1 (neg h0) (neg h0')

/-- `s` is the part of a best core between two observations, all bins are high, and it has a
free cut around `t`. -/
structure FreePart (f : ℝ → ℝ) (D : Set ℝ) (ω A B t : ℝ) (X : Fin n → ℝ) (P Q : Knot)
    (s : List Knot) : Prop where
  best : Rigid.IsBest f n (Gap.knots D X) P Q s
  high : ∀ u p q v, s = u ++ p :: q :: v → High f n ω p q
  first : ∃ a, X a = P.1
  last : ∃ b, X b = Q.1
  place : ∀ y ∈ s, y.1 ∈ Icc A B
  cut : ∃ u p k q v, s = u ++ p :: k :: q :: v ∧ p.2 < k.2 ∧ k.2 < q.2 ∧ t ∈ Ioo p.1 q.1 ∧
    height n p k = height n k q ∧ mean f p k = mean f k q

/-- **Lemma F on a part of the line.** -/
theorem free_null (hf : Density f) (hD : D.OrdConnected) (hc : ContinuousOn f D)
    (hg : Continuous g) (e : ∀ x ∈ Icc A B, f x = g x)
    (hP : Peak g A t B ∨ Peak (fun x => -g x) A t B) :
    ∀ᵐ X ∂samples f n, ∀ P Q s, ¬ FreePart f D ω A B t X P Q s := by
  refine (FreeCuts.sampleLaw_ac f n) (measure_mono_null
    (t := ⋃ a : ℕ × List ℕ × Fin n × Fin n × ℕ,
      Case f g D ω A B t a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) (fun X hX => ?_)
    (measure_iUnion_null fun a => case_null hf hD hc hg hP _ _ _ _ _))
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hX
  obtain ⟨P, Q, s, h, hh, ⟨a, ha⟩, ⟨b, hb⟩, hI, u, p, k, q, v, es, c1, c2, ht, h3, h4⟩ := hX
  have hl : s.length = s.length - 1 + 1 := by rw [es]; simp; omega
  set N := s.length - 1 with hN
  let z : ℕ → ℝ := fun i => (s.getD i (0, 0)).1
  let c : List ℕ := s.map Prod.snd
  have ec (i : ℕ) : c.getD i 0 = (s.getD i (0, 0)).2 := List.getD_map (d := ((0, 0) : Knot)) ..
  have ek : s = knots N z fun i => c.getD i 0 := by
    simp only [ec]; exact UniqueKnots.knots_of_list hl
  obtain ⟨-, e0, eN, -⟩ := isSeg_knots.1 (ek ▸ h).1
  have g1 : s.getD u.length (0, 0) = p := by rw [es]; simp
  have g2 : s.getD (u.length + 1) (0, 0) = k := by
    rw [es, List.getD_append_right _ _ _ _ (by omega)]; simp
  have g3 : s.getD (u.length + 2) (0, 0) = q := by
    rw [es, List.getD_append_right _ _ _ _ (by omega)]; simp
  have hj : u.length + 1 < N := by rw [hN, es]; simp
  have ch := FreeCuts.Notch.chain_iff.1 h.1.chain
  rw [es] at ch
  have ch := (List.pairwise_append.1 ch).2.1
  have l1 : p.1 < k.1 := ((List.pairwise_cons.1 ch).1 k (by simp)).1
  have l2 : k.1 < q.1 := ((List.pairwise_cons.1 (List.pairwise_cons.1 ch).2).1 q (by simp)).1
  refine mem_iUnion.2
    ⟨(N, c, a, b, u.length), z, ?_, fun i hi => ?_, ?_, ?_, fun i hi => ?_, hj, ?_⟩
  · rw [e0, eN]; exact ek ▸ h
  · obtain ⟨u', v', e'⟩ := UniqueKnots.split_two (z := z) (c := fun i => c.getD i 0) hi
    exact hh u' _ _ v' (ek.trans e')
  · rw [ha, ← e0]
  · rw [hb, ← eN]
  · exact hI (z i, c.getD i 0) (by rw [ek]; exact mem_knots.2 ⟨i, hi, rfl⟩)
  · simp only [ec, z, g1, g2, g3]
    refine ⟨c1, c2, ht, ?_⟩
    obtain ⟨s0, s1⟩ := share_mem c1 c2
    rw [← bal_congr (f := f) s0.le s1.le (l1.trans l2).le fun x hx =>
      e x ⟨(hI p (by rw [es]; simp)).1.trans hx.1, hx.2.trans (hI q (by rw [es]; simp)).2⟩]
    exact bal_zero (Fin.pos a) l1 l2 c1 c2 h3 h4

end OneCount
