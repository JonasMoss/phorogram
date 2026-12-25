module

public import TameBins.RestInside
import Mathlib.Tactic

/-!
# The bins of an arm, counted in parts

An interval `A` is divided into parts `[a i, b i]` and a tail `V`, up to places without data. Then the
number of bins in `A` is at least the sum of the numbers in the parts (`parts_le`). It is at most this
sum plus 2 for each part that has data, plus the number of observations in the tail (`le_parts`).
-/

open Set
@[expose] public section
namespace TameBins.Zone.Parts
open FreeCuts (Knot below upto)
open Rest (inside)

variable {n : ℕ} {X : Fin n → ℝ} {s : List Knot} {P Q P₀ : Knot → Knot → Prop} {ι : Type*}

open Classical in
/-- The number of pairs of neighbours with the property `P`. -/
noncomputable def tally (P : Knot → Knot → Prop) : List Knot → ℕ
  | [] => 0
  | [_] => 0
  | p :: q :: s => (if P p q then 1 else 0) + tally P (q :: s)

theorem inside_eq (I : Set ℝ) : ∀ s, inside I s = tally (fun p q => p.2 < q.2 ∧ p.1 ∈ I ∧ q.1 ∈ I) s
  | [] => rfl
  | [_] => rfl
  | p :: q :: s => by
    rw [inside, tally, inside_eq I (q :: s)]; congr

/-- What holds for the knots and their order. -/
def Link (s : List Knot) (p q : Knot) : Prop := p ∈ s ∧ q ∈ s ∧ p.1 < q.1 ∧ p.2 ≤ q.2

theorem link_tail {p q x y : Knot} (h : Link (q :: s) x y) : Link (p :: q :: s) x y :=
  ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2.1, h.2.2⟩

theorem link_head {p q : Knot} (h : Steps (p :: q :: s)) : Link (p :: q :: s) p q :=
  ⟨by simp, by simp, (List.isChain_cons_cons.1 h).1⟩

theorem tally_le_sum (A : Finset ι) {R : ι → Knot → Knot → Prop} : ∀ s, Steps s →
    (∀ p q, Link s p q → P p q → P₀ p q ∨ ∃ i ∈ A, R i p q) →
      tally P s ≤ tally P₀ s + ∑ i ∈ A, tally (R i) s
  | [], _, _ => by simp [tally]
  | [_], _, _ => by simp [tally]
  | p :: q :: s, h, hP => by
    classical
    have ih := tally_le_sum A (q :: s) (List.isChain_cons_cons.1 h).2 fun x y k => hP x y (link_tail k)
    simp only [tally, Finset.sum_add_distrib]
    have key : (if P p q then 1 else 0) ≤ (if P₀ p q then 1 else 0) +
        ∑ i ∈ A, (if R i p q then 1 else 0) := by
      split_ifs with h1 h2
      · omega
      · obtain ⟨i, hi, h3⟩ := (hP p q (link_head h) h1).resolve_left h2
        have := Finset.single_le_sum (f := fun i => if R i p q then 1 else 0)
          (fun _ _ => Nat.zero_le _) hi
        simpa only [h3, ite_true, zero_add] using this
      · omega
      · omega
    omega

theorem sum_tally_le (A : Finset ι) {R : ι → Knot → Knot → Prop} : ∀ s, Steps s →
    (∀ p q, Link s p q → ∀ i ∈ A, R i p q → P p q ∧ ∀ j ∈ A, R j p q → i = j) →
      ∑ i ∈ A, tally (R i) s ≤ tally P s
  | [], _, _ => by simp [tally]
  | [_], _, _ => by simp [tally]
  | p :: q :: s, h, hP => by
    classical
    have ih := sum_tally_le A (q :: s) (List.isChain_cons_cons.1 h).2 fun x y k => hP x y (link_tail k)
    simp only [tally, Finset.sum_add_distrib]
    refine add_le_add ?_ ih
    rw [Finset.sum_boole]
    split_ifs with h1
    · refine Finset.card_le_one.2 fun i hi j hj => ?_
      simp only [Finset.mem_filter] at hi hj
      exact (hP p q (link_head h) i hi.1 hi.2).2 j hj.1 hj.2
    · rw [Finset.filter_eq_empty_iff.2 fun i hi h2 => h1 (hP p q (link_head h) i hi h2).1]
      simp

/-- Occupied bins have different numbers of observations to their left. -/
theorem tally_mem (S : Finset ℕ) : ∀ s, Steps s → tally (fun p q => p.2 < q.2 ∧ p.2 ∈ S) s ≤
    (S.filter fun m => ∀ p ∈ s.head?, p.2 ≤ m).card
  | [], _ => by simp [tally]
  | [_], _ => by simp [tally]
  | p :: q :: s, h => by
    classical
    have h1 := List.isChain_cons_cons.1 h
    have ih := tally_mem S (q :: s) h1.2
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', tally] at ih ⊢
    have hsub : (S.filter fun m => q.2 ≤ m) ⊆ S.filter fun m => p.2 ≤ m := fun m hm => by
      simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, h1.1.2.trans hm.2⟩
    split_ifs with h2
    · have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
        ⟨p.2, by simp [h2.2], by simp [h2.1]⟩)
      omega
    · have := Finset.card_le_card hsub
      omega

/-- At most one bin goes over the `M`-th observation. -/
theorem tally_over (M : ℕ) : ∀ s, Steps s → tally (fun p q => p.2 < M ∧ M ≤ q.2) s ≤
    if ∀ p ∈ s.head?, p.2 < M then 1 else 0
  | [], _ => by simp [tally]
  | [_], _ => by simp [tally]
  | p :: q :: s, h => by
    have h1 := List.isChain_cons_cons.1 h
    have ih := tally_over M (q :: s) h1.2
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq', tally] at ih ⊢
    have := h1.1.2
    split_ifs at ih ⊢ <;> omega

/-! ## Observations -/

theorem upto_eq (hX : Function.Injective X) (k : Fin n) : upto X (X k) = below X (X k) + 1 := by
  classical
  have : (Finset.univ.filter fun i => X i ≤ X k) =
      insert k (Finset.univ.filter fun i => X i < X k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [le_iff_eq_or_lt, hX.eq_iff]
  unfold upto below
  rw [this, Finset.card_insert_of_notMem (by simp)]

/-- Every number below `n` is the number of observations to the left of one of them. -/
theorem exists_rank (hX : Function.Injective X) {m : ℕ} (hm : m < n) : ∃ k, below X (X k) = m := by
  have hlt (k : Fin n) : below X (X k) < n := by
    have := FreeCuts.upto_le X (X k)
    rw [upto_eq hX] at this; omega
  let r : Fin n → Fin n := fun k => ⟨below X (X k), hlt k⟩
  have hr : Function.Injective r := by
    intro i j hij
    have hij : below X (X i) = below X (X j) := by simpa [r] using hij
    by_contra hne
    rcases lt_or_gt_of_ne (hX.ne hne) with h | h
    · have := FreeCuts.upto_le_below X h; rw [upto_eq hX] at this; omega
    · have := FreeCuts.upto_le_below X h; rw [upto_eq hX] at this; omega
  obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.1 hr ⟨m, hm⟩
  exact ⟨k, by simpa [r] using hk⟩

/-- The first observation of an occupied bin. -/
theorem first_obs (hX : Function.Injective X) {p q : Knot} (hp : below X p.1 ≤ p.2)
    (hq : q.2 ≤ upto X q.1) (h : p.2 < q.2) : ∃ k, below X (X k) = p.2 ∧ X k ∈ Icc p.1 q.1 := by
  obtain ⟨k, hk⟩ := exists_rank hX (h.trans_le (hq.trans (FreeCuts.upto_le X _)))
  have h1 := upto_eq hX k
  refine ⟨k, hk, not_lt.1 fun h2 => ?_, not_lt.1 fun h2 => ?_⟩
  · have := FreeCuts.upto_le_below X h2; omega
  · have := FreeCuts.upto_le_below X h2; omega

/-- The number of observations in a set. -/
noncomputable def obs (X : Fin n → ℝ) (V : Set ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i => X i ∈ V).card

/-- The bins with first observation in `V`. -/
def FirstIn (X : Fin n → ℝ) (V : Set ℝ) (p q : Knot) : Prop :=
  p.2 < q.2 ∧ ∃ k, X k ∈ V ∧ below X (X k) = p.2

theorem tally_mono (h : Steps s) (hP : ∀ p q, Link s p q → P p q → Q p q) : tally P s ≤ tally Q s := by
  simpa using tally_le_sum (P₀ := Q) (∅ : Finset ℕ) (R := fun _ => P) s h fun p q k k' =>
    .inl (hP p q k k')

theorem firstIn_le (hs : Steps s) (V : Set ℝ) : tally (FirstIn X V) s ≤ obs X V := by
  classical
  let S := (Finset.univ.filter fun i => X i ∈ V).image fun k => below X (X k)
  refine (tally_mono hs (Q := fun p q => p.2 < q.2 ∧ p.2 ∈ S) fun p q _ h => ⟨h.1, ?_⟩).trans
    ((tally_mem S s hs).trans ((Finset.card_filter_le _ _).trans ?_))
  · obtain ⟨k, h1, h2⟩ := h.2
    exact Finset.mem_image.2 ⟨k, by simpa using h1, h2⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    unfold obs; congr

/-- The knots have admissible counts. -/
def Fits (X : Fin n → ℝ) (s : List Knot) : Prop := ∀ z ∈ s, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1

theorem inside_le_firstIn (hX : Function.Injective X) (hs : Steps s) (hc : Fits X s) {A : Set ℝ}
    (hA : A.OrdConnected) : inside A s ≤ tally (FirstIn X A) s := by
  rw [inside_eq]
  refine tally_mono hs fun p q hl h => ⟨h.1, ?_⟩
  obtain ⟨k, h1, h2⟩ := first_obs hX (hc p hl.1).1 (hc q hl.2.1).2 h.1
  exact ⟨k, hA.out h.2.1 h.2.2 h2, h1⟩

theorem inside_le_obs (hX : Function.Injective X) (hs : Steps s) (hc : Fits X s) {A : Set ℝ}
    (hA : A.OrdConnected) : inside A s ≤ obs X A :=
  (inside_le_firstIn hX hs hc hA).trans (firstIn_le hs A)

/-- The bins with first observation in `(a,b)`: at most two of them do not lie in `[a,b]`. -/
theorem firstIn_part (hX : Function.Injective X) (hs : Steps s) (hc : Fits X s) (a b : ℝ) :
    tally (FirstIn X (Ioo a b)) s ≤ inside (Icc a b) s + 2 * min 1 (obs X (Icc a b)) := by
  classical
  rcases Nat.eq_zero_or_pos (obs X (Icc a b)) with h0 | h0
  · have := firstIn_le (X := X) hs (Ioo a b)
    have h1 : obs X (Ioo a b) ≤ obs X (Icc a b) := by
      unfold obs
      exact Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact Ioo_subset_Icc_self hi
    omega
  rw [min_eq_left h0, inside_eq]
  let R : Bool → Knot → Knot → Prop := fun c p q =>
    if c then p.2 < q.2 ∧ p.2 ∈ ({below X a} : Finset ℕ) else p.2 < below X b ∧ below X b ≤ q.2
  have h1 := tally_le_sum (P := FirstIn X (Ioo a b)) (R := R)
    (P₀ := fun p q => p.2 < q.2 ∧ p.1 ∈ Icc a b ∧ q.1 ∈ Icc a b) Finset.univ s hs ?_
  · have h2 := (tally_mem {below X a} s hs).trans (Finset.card_filter_le _ _)
    have h3 := tally_over (below X b) s hs
    rw [Finset.card_singleton] at h2
    have h4 : tally (fun p q => p.2 < below X b ∧ below X b ≤ q.2) s ≤ 1 := by
      split_ifs at h3 <;> omega
    simp only [Fintype.sum_bool, R] at h1
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1
    omega
  · rintro p q hl ⟨h2, k, h3, h4⟩
    rcases lt_or_ge p.1 a with h5 | h5
    · refine .inr ⟨true, by simp, h2, ?_⟩
      have k1 := (hc p hl.1).2.trans (FreeCuts.upto_le_below X h5)
      have k2 := (FreeCuts.below_le_upto X a).trans (FreeCuts.upto_le_below X h3.1)
      simp only [Finset.mem_singleton]; omega
    rcases lt_or_ge b q.1 with h6 | h6
    · refine .inr ⟨false, by simp, ?_⟩
      have k1 := (FreeCuts.below_le_upto X b).trans ((FreeCuts.upto_le_below X h6).trans (hc q hl.2.1).1)
      have k2 := FreeCuts.upto_le_below X h3.2
      rw [upto_eq hX] at k2
      show p.2 < below X b ∧ below X b ≤ q.2
      omega
    · exact .inl ⟨h2, ⟨h5, hl.2.2.1.le.trans h6⟩, h5.trans hl.2.2.1.le, h6⟩

/-! ## The parts -/

variable {A V : Set ℝ} {a b : ι → ℝ} {S : Finset ι}

/-- The bins of the parts are different bins of the whole. -/
theorem parts_le (hs : Steps s) (hA : ∀ i ∈ S, Icc (a i) (b i) ⊆ A)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) :
    ∑ i ∈ S, inside (Icc (a i) (b i)) s ≤ inside A s := by
  simp only [inside_eq]
  refine sum_tally_le S s hs fun p q hl i hi h => ⟨⟨h.1, hA i hi h.2.1, hA i hi h.2.2⟩,
    fun j hj h' => ?_⟩
  by_contra hij
  have key {a b : ℝ} (h1 : p.1 ∈ Icc a b) (h2 : q.1 ∈ Icc a b) : (p.1 + q.1) / 2 ∈ Ioo a b :=
    ⟨by linarith [h1.1, hl.2.2.1], by linarith [h2.2, hl.2.2.1]⟩
  exact disjoint_left.1 (hd i hi j hj hij) (key h.2.1 h.2.2) (key h'.2.1 h'.2.2)

/-- The bins of the whole. -/
theorem le_parts (hX : Function.Injective X) (hs : Steps s) (hc : Fits X s) (hA : A.OrdConnected)
    (hcov : ∀ k, X k ∈ A → X k ∈ V ∨ ∃ i ∈ S, X k ∈ Ioo (a i) (b i)) :
    inside A s ≤ obs X V +
      ∑ i ∈ S, (inside (Icc (a i) (b i)) s + 2 * min 1 (obs X (Icc (a i) (b i)))) := by
  refine (inside_le_firstIn hX hs hc hA).trans ((tally_le_sum (P₀ := FirstIn X V) S
    (R := fun i => FirstIn X (Ioo (a i) (b i))) s hs ?_).trans
      (add_le_add (firstIn_le hs V) (Finset.sum_le_sum fun i _ => firstIn_part hX hs hc _ _)))
  rintro p q - ⟨h1, k, h2, h3⟩
  rcases hcov k h2 with h4 | ⟨i, hi, h4⟩
  exacts [.inl ⟨h1, k, h4, h3⟩, .inr ⟨i, hi, h1, k, h4, h3⟩]

end TameBins.Zone.Parts
