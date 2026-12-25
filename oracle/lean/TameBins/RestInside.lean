module

public import TameBins.RestInterface

/-!
# Counting the bins in pieces of the line

Let the line be cut into finitely many intervals `I i` at the points of a finite set `Z`, and leave out
those without data. Then the number of bins is the sum of the numbers of bins in the `I i`, up to
the number of points in `Z` (`sum_inside_le`, `inside_le_sum`), and `inside I s` depends on the
knots in `I` only (`inside_congr`).
-/

open Set
@[expose] public section
namespace TameBins.Rest
open FreeCuts (Knot below upto)

variable {I I' : Set ℝ} {s s' : List Knot} {p q : Knot} {n : ℕ} {ι : Type*}

theorem steps_iff : Steps s ↔ s.Pairwise fun a b => a.1 < b.1 ∧ a.2 ≤ b.2 := by
  let _ : Trans (fun a b : Knot => a.1 < b.1 ∧ a.2 ≤ b.2) (fun a b : Knot => a.1 < b.1 ∧ a.2 ≤ b.2)
    (fun a b : Knot => a.1 < b.1 ∧ a.2 ≤ b.2) := ⟨fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩
  exact List.isChain_iff_pairwise

theorem inside_mono (h : I ⊆ I') : ∀ s, inside I s ≤ inside I' s
  | [] => le_rfl
  | [_] => le_rfl
  | p :: q :: s => by
    have := inside_mono h (q :: s)
    unfold inside
    split_ifs with h1 h2
    · omega
    · exact absurd ⟨h1.1, h h1.2.1, h h1.2.2⟩ h2
    · omega
    · omega

/-- Parts that have at most one point in common. -/
theorem sum_inside_le [Fintype ι] {I : ι → Set ℝ} (hI : ∀ i j, i ≠ j → (I i ∩ I j).Subsingleton) :
    ∀ s, Steps s → ∑ i, inside (I i) s ≤ inside univ s
  | [], _ => by simp [inside]
  | [_], _ => by simp [inside]
  | p :: q :: s, h => by
    have h1 := List.isChain_cons_cons.1 h
    have ih := sum_inside_le hI (q :: s) h1.2
    classical
    simp only [inside, Finset.sum_add_distrib]
    refine add_le_add ?_ ih
    by_cases h2 : p.2 < q.2
    · simp only [h2, true_and, mem_univ, and_self, ite_true]
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
      refine Finset.card_le_one.2 fun i hi j hj => ?_
      by_contra hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact h1.1.1.ne (hI i j hij ⟨hi.1, hj.1⟩ ⟨hi.2, hj.2⟩)
    · simp [h2]

/-- If each occupied bin without a cut inside lies in one of the parts, then the parts miss at most
as many bins as there are cuts. -/
theorem inside_le_sum [Fintype ι] {I : ι → Set ℝ} (Z : Finset ℝ) : ∀ s, Steps s →
    (∀ p ∈ s, ∀ q ∈ s, p.1 < q.1 → p.2 < q.2 → (∀ z ∈ Z, z ∉ Ioo p.1 q.1) →
      ∃ i, p.1 ∈ I i ∧ q.1 ∈ I i) →
    inside univ s ≤ ∑ i, inside (I i) s + (Z.filter fun z => ∀ p ∈ s.head?, p.1 < z).card
  | [], _, _ => by simp [inside]
  | [_], _, _ => by simp [inside]
  | p :: q :: s, h, hs => by
    have h1 := List.isChain_cons_cons.1 h
    have ih := inside_le_sum Z (q :: s) h1.2 fun a ha b hb =>
      hs a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    classical
    simp only [inside, Finset.sum_add_distrib]
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq'] at ih ⊢
    have hsub : (Z.filter fun z => q.1 < z) ⊆ Z.filter fun z => p.1 < z := fun z hz => by
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, h1.1.1.trans hz.2⟩
    have hc := Finset.card_le_card hsub
    by_cases h2 : p.2 < q.2
    · simp only [h2, true_and, mem_univ, and_self, ite_true]
      by_cases h3 : ∀ z ∈ Z, z ∉ Ioo p.1 q.1
      · obtain ⟨i, hi⟩ := hs p (by simp) q (by simp) h1.1.1 h2 h3
        have h4 : 1 ≤ ∑ i, (if p.1 ∈ I i ∧ q.1 ∈ I i then 1 else 0) := by
          have := Finset.single_le_sum (f := fun i => if p.1 ∈ I i ∧ q.1 ∈ I i then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simpa only [hi, and_self, ite_true] using this
        omega
      · push Not at h3
        obtain ⟨z, hz, hz'⟩ := h3
        have h5 := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
          ⟨z, by simp [hz, hz'.1], by simp [hz'.2.le]⟩)
        omega
    · simp [h2]
      omega

theorem inside_cons_le (I : Set ℝ) (p : Knot) (s : List Knot) :
    inside I s ≤ inside I (p :: s) := by
  cases s with
  | nil => simp [inside]
  | cons q s => simp [inside]

/-- Only the knots in `I` matter. -/
theorem inside_filter [DecidablePred (· ∈ I)] (hI : I.OrdConnected) : ∀ s, Steps s →
    inside I s = inside univ (s.filter fun p => p.1 ∈ I)
  | [], _ => rfl
  | [p], _ => by by_cases h : p.1 ∈ I <;> simp [inside, h]
  | p :: q :: s, h => by
    have h1 := List.isChain_cons_cons.1 h
    have ih := inside_filter hI (q :: s) h1.2
    rw [inside, ih]
    by_cases hp : p.1 ∈ I
    · by_cases hq : q.1 ∈ I
      · simp [hp, hq, inside]
      · have h2 : ∀ z ∈ s, z.1 ∉ I := fun z hz hz' => hq (hI.out hp hz' ⟨h1.1.1.le,
          ((List.pairwise_cons.1 (steps_iff.1 h1.2)).1 z hz).1.le⟩)
        have e : s.filter (fun p => decide (p.1 ∈ I)) = [] := by simpa using h2
        simp [hp, hq, e, inside]
    · simp [hp]

/-- Two lists with the same knots in `I` have the same bins in `I`. -/
theorem inside_congr (hI : I.OrdConnected) (h : Steps s) (h' : Steps s')
    (e : ∀ z : Knot, z.1 ∈ I → (z ∈ s ↔ z ∈ s')) : inside I s = inside I s' := by
  classical
  rw [inside_filter hI s h, inside_filter hI s' h']
  have k {s : List Knot} (h : Steps s) : (s.filter fun p => p.1 ∈ I).Pairwise
      fun a b => a.1 < b.1 ∧ a.2 ≤ b.2 := (steps_iff.1 h).filter _
  congr 1
  refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd h1.1 h2.1.asymm) (k h) (k h')
    ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun z => ?_)
  · exact (k h).imp fun h1 e => (e ▸ h1.1).false
  · exact (k h').imp fun h1 e => (e ▸ h1.1).false
  · simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨(e z h.2).1 h.1, h.2⟩, fun h => ⟨(e z h.2).2 h.1, h.2⟩⟩

/-- The length of the contents, up to the infinite end bins. -/
theorem right_length (n : ℕ) : ∀ s, inside univ s ≤ (Gap.right n s).length ∧
    (Gap.right n s).length ≤ inside univ s + 1
  | [] => by simp [inside, Gap.right]
  | [p] => by rw [inside, Gap.right]; split_ifs <;> simp
  | p :: q :: s => by
    have := right_length n (q :: s)
    rw [inside, Gap.right]
    by_cases h : p.2 < q.2
    · simp only [h, mem_univ, and_self, ite_true, List.length_cons]; omega
    · simpa [h] using this

theorem cells_length (n : ℕ) (s : List Knot) : inside univ s ≤ (Gap.cells n s).length ∧
    (Gap.cells n s).length ≤ inside univ s + 2 := by
  cases s with
  | nil => simp [inside, Gap.cells]
  | cons p s =>
    have := right_length n (p :: s)
    rw [Gap.cells]
    split_ifs
    · rw [List.length_cons]; omega
    · omega

/-- An occupied bin has an observation. -/
theorem exists_obs {X : Fin n → ℝ} (hp : below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1)
    (hq : below X q.1 ≤ q.2 ∧ q.2 ≤ upto X q.1) (h : p.2 < q.2) : ∃ i, X i ∈ Icc p.1 q.1 := by
  by_contra hc
  push Not at hc
  have : upto X q.1 ≤ below X p.1 := by
    unfold upto below
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra h1
    exact hc i ⟨not_lt.1 h1, hi⟩
  omega

end TameBins.Rest
