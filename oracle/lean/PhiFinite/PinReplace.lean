module

public import PhiFinite.PinSide

/-! # Lemma P

See `oracle/notes/phi-law-finite.md`, section 8. If the path is flat around c, the knots near c can
be replaced by c and at most two even points. This raises the cost by at most 6γ. The proof is that
of `pin_cut` in `SharpCount.Pinning` with η = 0. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh

section
variable {δ γ : ℝ} {W : ℕ → ℝ} {π : Finset ℕ} {G Λ m : ℕ}

/-- **Lemma P.** The knots of π strictly between lo π (c-G) and hi π (c+G-1) are replaced by c and
at most two even points. -/
theorem pin_replace {s c : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64)
    (hG : γ/2 ≤ G*δ) (hG1 : G*δ ≤ γ) (hs : s ∈ π) (hm : m ∈ π) (h1 : s + G ≤ c) (h2 : c + G ≤ m)
    (hc : Even c)
    (hf : ∀ x, lo π (c-G) ≤ x → x ≤ hi π (c+G-1) → Flat δ W γ c x) :
    ∃ π' : Finset ℕ, c ∈ π' ∧ (∀ k ∈ π', k ∈ π ∨ Even k) ∧
      (∀ k, k ≤ lo π (c-G) ∨ hi π (c+G-1) ≤ k → (k ∈ π' ↔ k ∈ π)) ∧
      (∀ i j, Next π' i j → Next π i j ∨ γ/2 ≤ δ * ((j:ℝ) - i)) ∧
      tot (cst δ W) π' s m ≤ tot (cst δ W) π s m + 6*γ := by
  have hG0 : 0 < G := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hG; linarith
  have hGδ : 0 < G*δ := by positivity
  have hp := lo_mem hs (show s ≤ c-G by omega)
  have hq := hi_mem hm (show c+G-1 < m by omega)
  have a1 := lo_le π (c-G)
  have a2 := lt_hi hm (show c+G-1 < m by omega)
  have a3 := hi_le hm (show c+G-1 < m by omega)
  have a4 := le_lo hs (show s ≤ c-G by omega)
  have ho := old_cost (W := W) hδ hs hm hG0 h1 h2
  set p := lo π (c-G)
  set q := hi π (c+G-1)
  have g1 : G*δ ≤ wid δ p c := by
    unfold wid; gcongr
    have : ((p+G : ℕ):ℝ) ≤ c := Nat.cast_le.2 (by omega)
    push_cast at this; linarith
  have g2 : G*δ ≤ wid δ c q := by
    unfold wid; gcongr
    have : ((c+G : ℕ):ℝ) ≤ q := Nat.cast_le.2 (by omega)
    push_cast at this; linarith
  have u1 := left_bins hδ hδ1 hγ hγ1 (show p < c by omega) (hG.trans g1)
    fun x hx hx' => hf x (by omega) (by omega)
  have u2 := right_bins hδ hδ1 hγ hγ1 (show c < q by omega) (hG.trans g2)
    fun x hx hx' => hf x (by omega) (by omega)
  obtain ⟨A, hA, hAt⟩ := side_new hδ hδ1 hγ1 hGδ hG hG1 g1 u1.1 u1.2
  obtain ⟨B, hB, hBt⟩ := side_new hδ hδ1 hγ1 hGδ hG hG1 g2 u2.1 u2.2
  set π' := π.filter (fun k => k ≤ p ∨ q ≤ k) ∪ ({c} ∪ (A ∪ B)) with hπ'
  have mem (k : ℕ) : k ∈ π' ↔ (k ∈ π ∧ (k ≤ p ∨ q ≤ k)) ∨ k = c ∨ k ∈ A ∨ k ∈ B := by
    simp only [hπ', Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
  have out (k : ℕ) (hk : k ≤ p ∨ q ≤ k) : k ∈ π' ↔ k ∈ π := by
    rw [mem]
    constructor
    · rintro (h | h | h | h)
      · exact h.1
      · omega
      · have := hA k h; omega
      · have := hB k h; omega
    · exact fun h => .inl ⟨h, hk⟩
  have hc' : c ∈ π' := (mem c).2 (.inr (.inl rfl))
  have hp' : p ∈ π' := (out p (.inl le_rfl)).2 hp
  have hq' : q ∈ π' := (out q (.inr le_rfl)).2 hq
  have inA (k : ℕ) (k1 : p < k) (k2 : k < c) : k ∈ π' ↔ k ∈ A := by
    rw [mem]
    constructor
    · rintro (h | h | h | h)
      · omega
      · omega
      · exact h
      · have := hB k h; omega
    · exact fun h => .inr (.inr (.inl h))
  have inB (k : ℕ) (k1 : c < k) (k2 : k < q) : k ∈ π' ↔ k ∈ B := by
    rw [mem]
    constructor
    · rintro (h | h | h | h)
      · omega
      · omega
      · have := hA k h; omega
      · exact h
    · exact fun h => .inr (.inr (.inr h))
  obtain ⟨t1, n1⟩ := hAt π' hp' hc' inA
  obtain ⟨t2, n2⟩ := hBt π' hc' hq' inB
  refine ⟨π', hc', fun k hk => ?_, out, fun i j hij => ?_, ?_⟩
  · rcases (mem k).1 hk with h | h | h | h
    · exact .inl h.1
    · exact .inr (h ▸ hc)
    · exact .inr (hA k h).1
    · exact .inr (hB k h).1
  · have hw : δ * ((j:ℝ) - i) = wid δ i j := mul_comm _ _
    rw [hw]
    obtain ⟨hi, hj, hlt, hn⟩ := id hij
    have d1 := hn p hp'
    have d2 := hn c hc'
    have d3 := hn q hq'
    rcases le_or_gt j p with h3 | h3
    · refine .inl ⟨(out i (by omega)).1 hi, (out j (by omega)).1 hj, hlt, fun k hk => ?_⟩
      by_cases h4 : k ≤ p
      · exact hn k ((out k (.inl h4)).2 hk)
      · omega
    · rcases le_or_gt q i with h4 | h4
      · refine .inl ⟨(out i (by omega)).1 hi, (out j (by omega)).1 hj, hlt, fun k hk => ?_⟩
        by_cases h5 : q ≤ k
        · exact hn k ((out k (.inr h5)).2 hk)
        · omega
      · right
        rcases le_or_gt j c with h5 | h5
        · exact n1 i j hij (by omega) h5
        · exact n2 i j hij (by omega) (by omega)
  · have hs' : s ∈ π' := (out s (.inl a4)).2 hs
    have hm' : m ∈ π' := (out m (.inr a3)).2 hm
    have e1 : tot (cst δ W) π' s p = tot (cst δ W) π s p :=
      tot_congr hs' hp' (fun k _ hk => out k (.inl hk)) a4
    have e2 : tot (cst δ W) π' q m = tot (cst δ W) π q m :=
      tot_congr hq' hm' (fun k hk _ => out k (.inr hk)) a3
    have z1 := tot_add (cst δ W) π a4 (show p ≤ m by omega)
    have z2 := tot_add (cst δ W) π (show p ≤ q by omega) a3
    have y1 := tot_add (cst δ W) π' a4 (show p ≤ m by omega)
    have y2 := tot_add (cst δ W) π' (show p ≤ q by omega) a3
    have y3 := tot_add (cst δ W) π' (show p ≤ c by omega) (show c ≤ q by omega)
    linarith

/-- All pins at once, by induction over C. -/
theorem pin_all (hδ : 0 < δ) (hδ1 : δ ≤ 1/128) (hγ : 0 < γ) (hγ1 : γ ≤ 1/64) (hG : γ/2 ≤ G*δ)
    (hG1 : G*δ ≤ γ) (hGΛ : G ≤ Λ) (hπ : Part π m) {C : Finset ℕ} (hC : Pinned δ γ G Λ W π m C) :
    ∃ π' : Finset ℕ, Part π' m ∧ C ⊆ π' ∧ (∀ k ∈ π', k ∈ π ∨ Even k) ∧
      (∀ k, (∀ c ∈ C, k ≤ lo π (c-G) ∨ hi π (c+G-1) ≤ k) → (k ∈ π' ↔ k ∈ π)) ∧
      (∀ i j, Next π' i j → Next π i j ∨ γ/2 ≤ δ * ((j:ℝ) - i)) ∧
      tot (cst δ W) π' 0 m ≤ tot (cst δ W) π 0 m + 6*γ*C.card := by
  have hG0 : 0 < G := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hG; linarith
  induction C using Finset.induction_on_max with
  | empty => exact ⟨π, hπ, by simp, fun k hk => .inl hk, fun k _ => Iff.rfl, fun i j h => .inl h,
      by simp⟩
  | insert c C hlt ih =>
    obtain ⟨π₁, p1, p2, p3, p4, p5, p6⟩ := ih fun x hx => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hC x (Finset.mem_insert_of_mem hx)
      exact ⟨b1, b2, b3, b4, b5, b6, fun y hy => b7 y (Finset.mem_insert_of_mem hy)⟩
    obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hC c (Finset.mem_insert_self c C)
    -- near c the partition π₁ is the old one
    have far (x : ℕ) (hx : x ∈ C) : hi π (x+G-1) ≤ lo π (c-G) := by
      obtain ⟨-, -, -, -, -, c6, c7⟩ := hC x (Finset.mem_insert_of_mem hx)
      have := c7 c (Finset.mem_insert_self c C) (hlt x hx)
      omega
    have old (k : ℕ) (hk : lo π (c-G) ≤ k) : k ∈ π₁ ↔ k ∈ π :=
      p4 k fun x hx => .inr ((far x hx).trans hk)
    have l0 := lo_le π (c-G)
    have l1 := lo_mem hπ.1 (Nat.zero_le (c-G))
    have r1 := hi_mem hπ.2.1 (show c+G-1 < m by omega)
    have r2 := lt_hi hπ.2.1 (show c+G-1 < m by omega)
    have el : lo π₁ (c-G) = lo π (c-G) := by
      refine lo_eq ((old _ le_rfl).2 l1) l0 (Nat.lt_succ_self _) fun k hk h => ?_
      by_contra h3
      exact absurd (le_lo ((old k h.le).1 hk) (by omega)) (not_le.2 h)
    have er : hi π₁ (c+G-1) = hi π (c+G-1) := by
      refine le_antisymm (hi_le ((old _ (by omega)).2 r1) r2) ?_
      have h3 := lt_hi p1.2.1 (show c+G-1 < m by omega)
      have h4 := hi_mem p1.2.1 (show c+G-1 < m by omega)
      exact hi_le ((old _ (by omega)).1 h4) h3
    obtain ⟨π₂, q1, q2, q3, q4, q5⟩ := pin_replace (s := 0) hδ hδ1 hγ hγ1 hG hG1 p1.1 p1.2.1
      (show 0 + G ≤ c by omega) (show c + G ≤ m by omega) b1 (W := W) (by
        rw [el, er]
        exact fun x hx hx' => b4 x (by omega) (by omega))
    rw [el, er] at q3
    have hu : ∀ x ∈ C, lo π (x-G) ≤ lo π (c-G) := fun x hx => by
      have h3 := lo_le π (x-G)
      have h4 := far x hx
      have h5 := lt_hi hπ.2.1 (show x+G-1 < m by have := hlt x hx; omega)
      omega
    refine ⟨π₂, ⟨?_, ?_, fun k hk => ?_⟩, ?_, fun k hk => ?_, fun k hk => ?_, fun i j hij => ?_, ?_⟩
    · exact (q3 0 (.inl (Nat.zero_le _))).2 p1.1
    · exact (q3 m (.inr (by omega))).2 p1.2.1
    · by_contra h3
      exact h3 (p1.2.2 k ((q3 k (.inr (by omega))).1 hk))
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact q1
      · refine (q3 x (.inl ?_)).2 (p2 hx)
        have h4 := far x hx
        have h5 := lt_hi hπ.2.1 (show x+G-1 < m by have := hlt x hx; omega)
        omega
    · rcases q2 k hk with h | h
      · exact p3 k h
      · exact .inr h
    · rw [q3 k (hk c (Finset.mem_insert_self c C))]
      exact p4 k fun x hx => hk x (Finset.mem_insert_of_mem hx)
    · rcases q4 i j hij with h | h
      · exact p5 i j h
      · exact .inr h
    · rw [Finset.card_insert_of_notMem fun h => (hlt c h).false]
      push_cast
      linarith

end

end OracleCount.PhiFinite
