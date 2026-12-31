import Greedy.BlockTree

/-!
# A partition from good pieces and long bins

S is a set of allowed cuts in a block from p to q. Some pieces between the cuts ρ(J) and ρ(J+1) are good,
and have a known cost. The rest of the block is filled with bins of length at least ω, each so short that
no allowed cut lies in it at distance more than ω from both ends. Such a bin pays for the places y(i)
that it contains, and these places are in no good piece (`select`).
-/

open MeasureTheory Set
noncomputable section
namespace GreedyBlock

open GreedyStuck

variable {X : List ℝ} {f : ℝ → ℝ} {S : Set (Cut X)}

/-- There are cuts in S from l to r with loss at most e. -/
def Piece (f : ℝ → ℝ) (S : Set (Cut X)) (l r : Cut X) (e : ℝ) : Prop :=
  ∃ cs, Cuts l cs r ∧ (∀ c ∈ cs, c ∈ S) ∧ loss f l cs r ≤ e

theorem Piece.mono {l r : Cut X} {e e' : ℝ} (h : Piece f S l r e) (he : e ≤ e') : Piece f S l r e' := by
  obtain ⟨cs, h1, h2, h3⟩ := h
  exact ⟨cs, h1, h2, h3.trans he⟩

theorem Piece.append (hf : Continuous f) {l r c : Cut X} {e e' : ℝ} (h : Piece f S l c e) (hc : c ∈ S)
    (h' : Piece f S c r e') : Piece f S l r (e+e') := by
  obtain ⟨cs, h1, h2, h3⟩ := h
  obtain ⟨ds, k1, k2, k3⟩ := h'
  refine ⟨cs ++ c :: ds, cuts_append h1 k1, ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact h2 d h
    · rcases List.mem_cons.mp h with rfl | h
      · exact hc
      · exact k2 d h
  · rw [loss_append hf h1 k1]; exact add_le_add h3 k3

theorem Piece.single {l r : Cut X} {e : ℝ} (h : l.x < r.x) (he : loss f l [] r ≤ e) : Piece f S l r e :=
  ⟨[], increasing_nil.mpr h, by simp, he⟩

open scoped Classical in
/-- **Selection of a partition.** -/
theorem select (hf : Continuous f) {p q : Cut X} {ω : ℝ} (hω : 0 < ω) (hpq : p.x + ω ≤ q.x)
    {ρ : ℕ → Cut X} {Gd : Finset ℕ} {E : ℕ → ℝ}
    (hE : ∀ J ∈ Gd, 0 ≤ E J) (hsep : ∀ J J', J < J' → (ρ J).x + ω ≤ (ρ J').x)
    (hg : ∀ J ∈ Gd, ρ J ∈ S ∧ ρ (J+1) ∈ S ∧ p.x + ω ≤ (ρ J).x ∧ (ρ (J+1)).x + ω ≤ q.x ∧
      Piece f S (ρ J) (ρ (J+1)) (E J)) {I : Finset ℕ} {y : ℕ → ℝ} {c : ℕ → ℝ} (hc : ∀ i ∈ I, 0 ≤ c i)
    (hbin : ∀ s t : Cut X, p.x ≤ s.x → t.x ≤ q.x → s.x + ω ≤ t.x →
      (∀ d ∈ S, ¬(s.x + ω < d.x ∧ d.x < t.x - ω)) →
      loss f s [] t ≤ ∑ i ∈ I with s.x ≤ y i ∧ y i < t.x, c i) :
    Piece f S p q (∑ J ∈ Gd, E J + ∑ i ∈ I with ¬∃ J ∈ Gd, (ρ J).x ≤ y i ∧ y i < (ρ (J+1)).x, c i) := by
  set bad : ℕ → Prop := fun i => ¬∃ J ∈ Gd, (ρ J).x ≤ y i ∧ y i < (ρ (J+1)).x with hbad
  -- the statement for a start at s
  have key : ∀ N : ℕ, ∀ s : Cut X, p.x ≤ s.x → s.x + ω ≤ q.x → q.x - s.x ≤ N*ω →
      (∀ J ∈ Gd, s.x + ω ≤ (ρ J).x ∨ ρ J = s ∨ (ρ (J+1)).x ≤ s.x) →
      Piece f S s q (∑ J ∈ Gd with s.x ≤ (ρ J).x, E J + ∑ i ∈ I with bad i ∧ s.x ≤ y i, c i) := by
    intro N
    induction N with
    | zero => intro s _ h1 h2 _; simp at h2; linarith
    | succ N ih =>
      intro s h0 h1 h2 hinv
      by_cases hA : ∃ J ∈ Gd, ρ J = s
      · obtain ⟨J, hJ, rfl⟩ := hA
        obtain ⟨g1, g2, g3, g4, g5⟩ := hg J hJ
        have g6 := hsep J (J+1) (Nat.lt_succ_self J)
        have h3 := ih (ρ (J+1)) (by linarith) g4 (by push_cast at h2; linarith) (fun J' hJ' => by
          rcases lt_trichotomy J' (J+1) with h | h | h
          · right; right
            rcases (Nat.lt_succ_iff.mp h).eq_or_lt with h | h
            · rw [h]
            · rcases (Nat.succ_le_iff.mpr h).eq_or_lt with h | h
              · rw [show J'+1 = J from h]; linarith
              · have := hsep _ _ h
                linarith [show (ρ (J'+1)).x = (ρ J'.succ).x from rfl]
          · right; left; rw [h]
          · left; exact hsep _ _ h)
        refine (g5.append hf g2 h3).mono ?_
        rw [← add_assoc]
        refine add_le_add ?_ ?_
        · rw [← Finset.sum_insert (a := J) (f := E) (by
            simp only [Finset.mem_filter, not_and, not_le]; intro _; linarith)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hE i (Finset.mem_filter.mp hi).1
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact Finset.mem_filter.mpr ⟨hJ, le_rfl⟩
          · obtain ⟨k1, k2⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨k1, by linarith⟩
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hc i (Finset.mem_filter.mp hi).1
          intro i hi
          obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨k1, k2, by linarith⟩
      · push Not at hA
        have hinv' : ∀ J ∈ Gd, s.x + ω ≤ (ρ J).x ∨ (ρ (J+1)).x ≤ s.x := fun J hJ => by
          rcases hinv J hJ with h | h | h
          · exact Or.inl h
          · exact (hA J hJ h).elim
          · exact Or.inr h
        -- the step to the next cut t
        have step : ∀ t : Cut X, t ∈ S → s.x + ω ≤ t.x → t.x + ω ≤ q.x →
            (∀ J ∈ Gd, s.x + ω ≤ (ρ J).x → t.x ≤ (ρ J).x) →
            (∀ J ∈ Gd, t.x + ω ≤ (ρ J).x ∨ ρ J = t ∨ (ρ (J+1)).x ≤ t.x) →
            (∀ d ∈ S, ¬(s.x + ω < d.x ∧ d.x < t.x - ω)) →
            Piece f S s q (∑ J ∈ Gd with s.x ≤ (ρ J).x, E J + ∑ i ∈ I with bad i ∧ s.x ≤ y i, c i) := by
          intro t ht t1 t2 t3 t4 t5
          have h3 := ih t (by linarith) t2 (by push_cast at h2; linarith) t4
          have h4 : Piece f S s t (∑ i ∈ I with s.x ≤ y i ∧ y i < t.x, c i) :=
            Piece.single (by linarith) (hbin s t h0 (by linarith) t1 t5)
          refine (h4.append hf ht h3).mono ?_
          rw [add_left_comm]
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hE i (Finset.mem_filter.mp hi).1
            intro i hi
            obtain ⟨k1, k2⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨k1, by linarith⟩
          · rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun i _ k1 k2 => by linarith [k1.2, k2.2])]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hc i (Finset.mem_filter.mp hi).1
            intro i hi
            rcases Finset.mem_union.mp hi with hi | hi
            · obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.mp hi
              refine Finset.mem_filter.mpr ⟨k1, ?_, k2⟩
              rintro ⟨J, hJ, k4, k5⟩
              rcases hinv' J hJ with h | h
              · linarith [t3 J hJ h]
              · linarith
            · obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.mp hi
              exact Finset.mem_filter.mpr ⟨k1, k2, by linarith⟩
        -- a cut close to the first one after s + ω
        have pickt : ∀ e : ℝ, (∃ d ∈ S, s.x + ω ≤ d.x ∧ d.x ≤ e - ω) → ∃ t ∈ S, s.x + ω ≤ t.x ∧ t.x ≤ e - ω ∧
            ∀ d ∈ S, ¬(s.x + ω < d.x ∧ d.x < t.x - ω) := by
          intro e ⟨d, hd, d1, d2⟩
          set A : Set ℝ := {x | ∃ d ∈ S, d.x = x ∧ s.x + ω ≤ x ∧ x ≤ e - ω} with hAd
          have hA0 : A.Nonempty := ⟨d.x, d, hd, rfl, d1, d2⟩
          have hAb : BddBelow A := ⟨s.x+ω, by rintro x ⟨_, _, _, h, _⟩; exact h⟩
          obtain ⟨x, ⟨t, ht, rfl, t1, t2⟩, t3⟩ := exists_lt_of_csInf_lt hA0 (lt_add_of_pos_right (sInf A) hω)
          refine ⟨t, ht, t1, t2, fun u hu ⟨u1, u2⟩ => ?_⟩
          have := csInf_le hAb ⟨u, hu, rfl, u1.le, by linarith⟩
          linarith
        by_cases hB : (Gd.filter fun J => s.x + ω ≤ (ρ J).x).Nonempty
        · -- the first good piece to the right
          set J0 := (Gd.filter fun J => s.x + ω ≤ (ρ J).x).min' hB with hJ0
          obtain ⟨j1, j2⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hB)
          rw [← hJ0] at j1 j2
          obtain ⟨g1, g2, g3, g4, g5⟩ := hg J0 j1
          have g6 := hsep J0 (J0+1) (Nat.lt_succ_self J0)
          have hfirst : ∀ J ∈ Gd, s.x + ω ≤ (ρ J).x → J = J0 ∨ (ρ J0).x + ω ≤ (ρ J).x := by
            intro J hJ h
            have := Finset.min'_le (Gd.filter fun J => s.x + ω ≤ (ρ J).x) J (Finset.mem_filter.mpr ⟨hJ, h⟩)
            rcases this.eq_or_lt with h | h
            · exact Or.inl h.symm
            · exact Or.inr (hsep _ _ h)
          by_cases hC : ∃ d ∈ S, s.x + ω ≤ d.x ∧ d.x ≤ (ρ J0).x - ω
          · obtain ⟨t, ht, t1, t2, t3⟩ := pickt _ hC
            refine step t ht t1 (by linarith) (fun J hJ h => ?_) (fun J hJ => ?_) t3
            · rcases hfirst J hJ h with rfl | h <;> linarith
            · rcases hinv' J hJ with h | h
              · left; rcases hfirst J hJ h with rfl | h <;> linarith
              · right; right; linarith
          · push Not at hC
            refine step (ρ J0) g1 j2 (by linarith) (fun J hJ h => ?_) (fun J hJ => ?_)
              (fun d hd ⟨d1, d2⟩ => by linarith [hC d hd d1.le])
            · rcases hfirst J hJ h with rfl | h <;> linarith
            · rcases hinv' J hJ with h | h
              · rcases hfirst J hJ h with rfl | h
                · right; left; rfl
                · left; exact h
              · right; right; linarith
        · have hnone : ∀ J ∈ Gd, ¬ s.x + ω ≤ (ρ J).x := fun J hJ h =>
            hB ⟨J, Finset.mem_filter.mpr ⟨hJ, h⟩⟩
          by_cases hC : ∃ d ∈ S, s.x + ω ≤ d.x ∧ d.x ≤ q.x - ω
          · obtain ⟨t, ht, t1, t2, t3⟩ := pickt _ hC
            refine step t ht t1 (by linarith) (fun J hJ h => (hnone J hJ h).elim) (fun J hJ => ?_) t3
            rcases hinv' J hJ with h | h
            · exact (hnone J hJ h).elim
            · right; right; linarith
          · push Not at hC
            refine (Piece.single (by linarith) (hbin s q h0 le_rfl h1
              fun d hd ⟨d1, d2⟩ => by linarith [hC d hd d1.le])).mono ?_
            refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i hi => hE i (Finset.mem_filter.mp hi).1) ?_
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hc i (Finset.mem_filter.mp hi).1
            intro i hi
            obtain ⟨k1, k2, k3⟩ := Finset.mem_filter.mp hi
            refine Finset.mem_filter.mpr ⟨k1, ?_, k2⟩
            rintro ⟨J, hJ, k4, k5⟩
            rcases hinv' J hJ with h | h
            · exact hnone J hJ h
            · linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((q.x-p.x)/ω)
  rw [div_le_iff₀ hω] at hN
  refine (key N p le_rfl hpq hN fun J hJ => Or.inl (hg J hJ).2.2.1).mono (add_le_add ?_ ?_)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hE i hi
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => hc i (Finset.mem_filter.mp hi).1
    intro i hi
    obtain ⟨k1, k2, -⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨k1, k2⟩

end GreedyBlock
