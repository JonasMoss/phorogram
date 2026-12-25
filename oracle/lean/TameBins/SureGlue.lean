module

public import TameBins.SureTop
public import TameBins.SureHit
public import TameBins.ArmPlainCount
import Mathlib.Tactic

/-!
# Best histograms and the sum over the blocks

Finitely many disjoint blocks, and a set `R` that contains the other observations. The sum of the
weights over the bins of a best histogram is at most the sum of the numbers `top` of the blocks up to
the errors, and some best histogram attains it (`glue`). The error is that of the blocks, two bins for
each block, and the number of bins that meet `R`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open FreeCuts (Knot below upto loss)
open OracleCount (Bins Batch draw)
open Zone (Setting)

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {D R : Set ℝ} {s : List Knot} {p q : Knot}
  {g : ℕ → ℝ} {ι : Type*} {I : Finset ι} {a b : ι → ℝ}

theorem tot_cont_cons (g : ℕ → ℝ) {J : Set ℝ} (hJ : J.OrdConnected) (h : Steps (p :: q :: s)) :
    tot g (cont J (p :: q :: s)) = (open Classical in if p.2 < q.2 ∧ p.1 ∈ J ∧ q.1 ∈ J then
      g (q.2 - p.2) else 0) + tot g (cont J (q :: s)) := by
  classical
  have h1 := List.isChain_cons_cons.1 h
  unfold cont
  by_cases hp : p.1 ∈ J
  · by_cases hq : q.1 ∈ J
    · simp only [List.filter_cons, hp, hq, decide_true, ite_true, contents, and_true]
      split_ifs <;> simp [tot]
    · have h2 : ∀ z ∈ s, z.1 ∉ J := fun z hz hz' => hq (hJ.out hp hz' ⟨h1.1.1.le,
        ((List.pairwise_cons.1 (Rest.steps_iff.1 h1.2)).1 z hz).1.le⟩)
      have e : s.filter (fun p => decide (p.1 ∈ J)) = [] := by simpa using h2
      simp [hp, hq, e, contents, tot]
  · simp [hp]

/-- The number of ends of blocks to the right of `t`. -/
def beyond (I : Finset ι) (a b : ι → ℝ) (t : ℝ) : ℕ :=
  (I.filter fun i => t < a i).card + (I.filter fun i => t < b i).card

theorem beyond_anti {t t' : ℝ} (h : t ≤ t') : beyond I a b t' ≤ beyond I a b t :=
  Nat.add_le_add
    (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h' => h.trans_lt h'))
    (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h' => h.trans_lt h'))

theorem beyond_lt {t t' : ℝ} (h : t ≤ t') {i : ι} (hi : i ∈ I)
    (h' : (t < a i ∧ a i ≤ t') ∨ (t < b i ∧ b i ≤ t')) : beyond I a b t' + 1 ≤ beyond I a b t := by
  have h1 : (I.filter fun i => t' < a i) ⊆ I.filter fun i => t < a i :=
    Finset.monotone_filter_right _ fun _ _ h' => h.trans_lt h'
  have h2 : (I.filter fun i => t' < b i) ⊆ I.filter fun i => t < b i :=
    Finset.monotone_filter_right _ fun _ _ h' => h.trans_lt h'
  have k1 := Finset.card_le_card h1
  have k2 := Finset.card_le_card h2
  unfold beyond
  rcases h' with h' | h'
  · have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset h1).2 ⟨i, by simp [hi, h'.1],
      by simp [h'.2]⟩)
    omega
  · have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset h2).2 ⟨i, by simp [hi, h'.1],
      by simp [h'.2]⟩)
    omega

/-- The bins to the right of a knot, up to those in the blocks. -/
theorem glue_right (hg : ∀ k, |g k| ≤ 1) (hX : Function.Injective X)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))
    (hR : ∀ k, X k ∈ R ∨ ∃ i ∈ I, X k ∈ Ico (a i) (b i)) : ∀ (s : List Knot) (p : Knot),
    Steps (p :: s) → (∀ z ∈ p :: s, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) →
    |tot g (Gap.right n (p :: s)) - ∑ i ∈ I, tot g (cont (Icc (a i) (b i)) (p :: s))| ≤
      hit (ranks X R) p.2 (Gap.right n (p :: s)) + beyond I a b p.1
  | [], p, _, hc => by
    have h0 (J : Set ℝ) : tot g (cont J [p]) = 0 := by
      classical
      unfold cont; by_cases h : p.1 ∈ J <;> simp [h, contents, tot]
    simp only [h0, Finset.sum_const_zero, sub_zero]
    rw [Gap.right]
    by_cases h1 : p.2 < n
    swap; · rw [ite_eq_right h1]; simp [tot, hit]
    rw [ite_eq_left h1]
    obtain ⟨k, hk⟩ := Zone.Parts.exists_rank hX h1
    have h2 := le_of_rank (i := k) (hc p (by simp)).1 hk.ge
    have h3 : 1 ≤ hit (ranks X R) p.2 [n - p.2] + beyond I a b p.1 := by
      rcases hR k with h4 | ⟨i, hi, h4⟩
      · have : ∃ r, p.2 ≤ r ∧ r < p.2 + (n - p.2) ∧ ranks X R r := ⟨p.2, le_rfl, by omega, k, h4, hk⟩
        rw [hit, ite_eq_left this]; omega
      · have := beyond_lt (a := a) (b := b) (t := p.1) (t' := b i) (h2.trans h4.2.le) hi
          (.inr ⟨h2.trans_lt h4.2, le_rfl⟩)
        omega
    have h5 : tot g [n - p.2] = g (n - p.2) := by simp [tot]
    rw [h5]
    exact (hg _).trans (by exact_mod_cast h3)
  | q :: s, p, h, hc => by
    classical
    have hpq := (List.isChain_cons_cons.1 h).1
    have ih := glue_right hg hX hd hR s q (List.isChain_cons_cons.1 h).2
      fun z hz => hc z (List.mem_cons_of_mem _ hz)
    have hmono := beyond_anti (I := I) (a := a) (b := b) hpq.1.le
    have e : ∑ i ∈ I, tot g (cont (Icc (a i) (b i)) (p :: q :: s)) =
        ∑ i ∈ I, (if p.2 < q.2 ∧ p.1 ∈ Icc (a i) (b i) ∧ q.1 ∈ Icc (a i) (b i) then
          g (q.2 - p.2) else 0) + ∑ i ∈ I, tot g (cont (Icc (a i) (b i)) (q :: s)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tot_cont_cons g ordConnected_Icc h]; congr!
    rw [Gap.right, e]
    by_cases h1 : p.2 < q.2
    swap
    · have h4 : p.2 = q.2 := by omega
      rw [ite_eq_right h1, h4]
      simp only [lt_self_iff_false, false_and, ite_false, Finset.sum_const_zero, zero_add]
      refine ih.trans ?_
      have : (beyond I a b q.1 : ℝ) ≤ beyond I a b p.1 := by exact_mod_cast hmono
      linarith
    have e1 : tot g ((q.2 - p.2) :: Gap.right n (q :: s)) =
      g (q.2 - p.2) + tot g (Gap.right n (q :: s)) := by simp [tot]
    rw [ite_eq_left h1, e1]
    have e2 : p.2 + (q.2 - p.2) = q.2 := by omega
    have hh : hit (ranks X R) q.2 (Gap.right n (q :: s)) ≤
        hit (ranks X R) p.2 ((q.2 - p.2) :: Gap.right n (q :: s)) := by
      rw [hit, e2]; omega
    simp only [h1, true_and]
    by_cases h2 : ∃ i ∈ I, p.1 ∈ Icc (a i) (b i) ∧ q.1 ∈ Icc (a i) (b i)
    · obtain ⟨i, hi, h3⟩ := h2
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => ite_eq_right fun h4 => ?_, ite_eq_left h3]
      · rw [add_sub_add_left_eq_sub]
        refine ih.trans ?_
        exact_mod_cast Nat.add_le_add hh hmono
      · exact disjoint_left.1 (hd j hj i hi hji) (show p.1 ∈ _ from
          ⟨h4.1.1, hpq.1.trans_le h4.2.2⟩) ⟨h3.1.1, hpq.1.trans_le h3.2.2⟩
    · rw [Finset.sum_eq_zero fun i hi => ite_eq_right fun h3 => h2 ⟨i, hi, h3⟩, zero_add]
      have hq := hc q (by simp)
      obtain ⟨k, hk⟩ := Zone.Parts.exists_rank hX (h1.trans_le (hq.2.trans (FreeCuts.upto_le X _)))
      have k1 := le_of_rank (i := k) (hc p (by simp)).1 hk.ge
      have k2 := lt_of_rank (i := k) hq.2 (hk ▸ h1)
      have h3 : hit (ranks X R) q.2 (Gap.right n (q :: s)) + beyond I a b q.1 + 1 ≤
          hit (ranks X R) p.2 ((q.2 - p.2) :: Gap.right n (q :: s)) + beyond I a b p.1 := by
        rcases hR k with h4 | ⟨i, hi, h4⟩
        · have : ∃ r, p.2 ≤ r ∧ r < q.2 ∧ ranks X R r := ⟨p.2, le_rfl, h1, k, h4, hk⟩
          rw [hit, e2, ite_eq_left this]; omega
        · have : beyond I a b q.1 + 1 ≤ beyond I a b p.1 := by
            refine beyond_lt hpq.1.le hi ?_
            by_cases h5 : p.1 < a i
            · exact .inl ⟨h5, h4.1.trans k2⟩
            · refine .inr ⟨k1.trans_lt h4.2, not_lt.1 fun h6 => h2 ⟨i, hi, ?_, ?_⟩⟩
              · exact ⟨not_lt.1 h5, k1.trans h4.2.le⟩
              · exact ⟨h4.1.trans k2, h6.le⟩
          omega
      have h3' : (hit (ranks X R) q.2 (Gap.right n (q :: s)) : ℝ) + beyond I a b q.1 + 1 ≤
          hit (ranks X R) p.2 ((q.2 - p.2) :: Gap.right n (q :: s)) + beyond I a b p.1 := by
        exact_mod_cast h3
      rw [add_sub_assoc]
      refine (abs_add_le _ _).trans ?_
      linarith [hg (q.2 - p.2)]

/-- **The bins of a histogram and those in the blocks.** -/
theorem glue_core (hg : ∀ k, |g k| ≤ 1) (hX : Function.Injective X)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))
    (hR : ∀ k, X k ∈ R ∨ ∃ i ∈ I, X k ∈ Ico (a i) (b i)) (h : Gap.IsCore D X s) :
    |tot g (Gap.cells n s) - ∑ i ∈ I, tot g (cont (Icc (a i) (b i)) s)| ≤
      hits X R (Gap.cells n s) + 2 * I.card := by
  obtain ⟨p, t, rfl, h1, -⟩ := h.exists_cons
  have h2 := glue_right hg hX hd hR t p h1.chain h1.count
  have h3 := h1.count p (by simp)
  have hb : beyond I a b p.1 ≤ 2 * I.card := by
    unfold beyond
    have := Finset.card_filter_le I fun i => p.1 < a i
    have := Finset.card_filter_le I fun i => p.1 < b i
    omega
  rw [hits, Gap.cells]
  by_cases h4 : 0 < p.2
  · rw [ite_eq_left h4, hit, zero_add]
    have e1 : tot g (p.2 :: Gap.right n (p :: t)) = g p.2 + tot g (Gap.right n (p :: t)) := by
      simp [tot]
    obtain ⟨k, hk⟩ := Zone.Parts.exists_rank hX (h4.trans_le (h3.2.trans (FreeCuts.upto_le X _)))
    have k2 := lt_of_rank (i := k) h3.2 (hk ▸ h4)
    have h5 : beyond I a b p.1 + 1 ≤ (open Classical in
        if ∃ r, 0 ≤ r ∧ r < p.2 ∧ ranks X R r then 1 else 0) + 2 * I.card := by
      rcases hR k with h6 | ⟨i, hi, h6⟩
      · have : ∃ r, 0 ≤ r ∧ r < p.2 ∧ ranks X R r := ⟨0, le_rfl, h4, k, h6, hk⟩
        rw [ite_eq_left this]; omega
      · have h7 := beyond_lt (a := a) (b := b) (t := min p.1 (a i) - 1) (t' := p.1)
          (by linarith [min_le_left p.1 (a i)]) hi
          (.inl ⟨by linarith [min_le_right p.1 (a i)], h6.1.trans k2⟩)
        have h8 : beyond I a b (min p.1 (a i) - 1) ≤ 2 * I.card := by
          unfold beyond
          have := Finset.card_filter_le I fun j => min p.1 (a i) - 1 < a j
          have := Finset.card_filter_le I fun j => min p.1 (a i) - 1 < b j
          omega
        omega
    have h5' : (beyond I a b p.1 : ℝ) + 1 ≤ ((open Classical in
        if ∃ r, 0 ≤ r ∧ r < p.2 ∧ ranks X R r then 1 else 0 : ℕ) : ℝ) + 2 * I.card := by
      exact_mod_cast h5
    rw [e1, add_sub_assoc, Nat.cast_add]
    refine (abs_add_le _ _).trans ?_
    linarith [hg p.2]
  · have h5 : p.2 = 0 := by omega
    rw [ite_eq_right h4]
    rw [h5] at h2
    have : (beyond I a b p.1 : ℝ) ≤ 2 * I.card := by exact_mod_cast hb
    linarith

/-- **Best histograms and the blocks.** -/
theorem glue {F : ι → ℝ → ℝ} {Z : ι → Batch → ℝ} {E : ι → ℝ} {y : ℝ} (hg : ∀ k, |g k| ≤ 1)
    (hf : Density f) (hD : IsClosed D) (hn : 0 < n) (hX : Function.Injective X)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))
    (hR : ∀ k, X k ∈ R ∨ ∃ i ∈ I, X k ∈ Ico (a i) (b i))
    (hB : ∀ i ∈ I, a i < b i ∧ (∃ a₃ b₃ Y₁ Y₂, Setting f D X (a i) (b i) a₃ b₃ Y₁ Y₂ ∧
      4 * (Y₁ + Y₂) + 1 ≤ E i) ∧ Continuous (F i) ∧ (∀ x ∈ Icc (a i) (b i), f x = F i x) ∧
      Dominates (Z i) (F i) n (a i) (b i) (draw n X))
    (hX' : ∀ i ∈ I, ∀ k, X k ≠ a i ∧ X k ≠ b i) (hy : ∀ c ∈ best f D X, (hits X R c : ℝ) ≤ y) :
    (∀ c ∈ best f D X, tot g c ≤ ∑ i ∈ I, top g (F i) n (a i) (b i) (Z i) (draw n X) +
      (∑ i ∈ I, E i + y + 2 * I.card)) ∧
    ((best f D X).Nonempty → ∃ c ∈ best f D X, ∑ i ∈ I, top g (F i) n (a i) (b i) (Z i) (draw n X) -
      (∑ i ∈ I, E i + y + 2 * I.card) ≤ tot g c) := by
  classical
  constructor
  · intro c hc
    obtain ⟨s, hs, rfl⟩ := Gap.exists_core hf hD hn hc
    have h1 := glue_core hg hX hd hR hs.1
    have h2 : ∑ i ∈ I, tot g (cont (Icc (a i) (b i)) s) ≤
        ∑ i ∈ I, (top g (F i) n (a i) (b i) (Z i) (draw n X) + E i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨k1, ⟨a₃, b₃, Y₁, Y₂, k2, k3⟩, k4, k5, k6⟩ := hB i hi
      have := (block_top hg k2 k1 k4 k5 (fun k => (hX' i hi k).1) (fun k => (hX' i hi k).2) k6 hs).1
      linarith
    rw [Finset.sum_add_distrib] at h2
    linarith [hy _ hc, (abs_le.1 h1).2]
  · rintro ⟨c, hc⟩
    obtain ⟨s, hs, -⟩ := Gap.exists_core hf hD hn hc
    -- one block after the other
    have key : ∀ J ⊆ I, ∃ s, Gap.IsBest f D X s ∧ ∀ i ∈ J,
        top g (F i) n (a i) (b i) (Z i) (draw n X) - E i ≤ tot g (cont (Icc (a i) (b i)) s) := by
      intro J
      induction J using Finset.induction_on with
      | empty => exact fun _ => ⟨s, hs, by simp⟩
      | insert i J hi ih =>
        intro hJ
        obtain ⟨s, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hJ)
        have hiI := hJ (Finset.mem_insert_self _ _)
        obtain ⟨k1, ⟨a₃, b₃, Y₁, Y₂, k2, k3⟩, k4, k5, k6⟩ := hB i hiI
        obtain ⟨s', h3, h4, h5⟩ :=
          (block_top hg k2 k1 k4 k5 (fun k => (hX' i hiI k).1) (fun k => (hX' i hiI k).2) k6 h1).2
        refine ⟨s', h3, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · linarith
        · have hjI := hJ (Finset.mem_insert_of_mem hj)
          rw [← cont_congr h1.1.chain h3.1.chain fun z hz => h4 z fun hz' => ?_]
          · exact h2 j hj
          -- an inner point of a block is not in another block
          have hji : i ≠ j := fun e => hi (e ▸ hj)
          have hj1 := (hB j hjI).1
          have hdj := hd i hiI j hjI hji
          rw [Ico_disjoint_Ico] at hdj
          have h6 := min_le_iff.1 hdj
          rcases h6 with h6 | h6 <;> rcases le_max_iff.1 h6 with h7 | h7 <;>
            linarith [hz.1, hz.2, hz'.1, hz'.2]
    obtain ⟨s', h1, h2⟩ := key I subset_rfl
    refine ⟨_, h1.mem_best hf, ?_⟩
    have h3 := glue_core hg hX hd hR h1.1
    have h4 := Finset.sum_le_sum h2
    rw [Finset.sum_sub_distrib] at h4
    linarith [hy _ (h1.mem_best hf), (abs_le.1 h3).1]

end TameBins.Sure
