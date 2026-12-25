module

public import TameBins.SparseFlipEnds
public import SharpCount.Contents
import Mathlib.Tactic

/-!
# The bins of several disjoint regions

Each region counts the bins whose last (or first) observation is in it. A bin whose observations are
all in one region is counted once. The other occupied bins meet the complement of the regions, or
two regions, and there are few of these.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Step
open OracleCount (Bins LineFit sampleMass sizeCount meets meetBins)

variable {n N : ℕ} {X : Fin n → ℝ} {B : Bins} {s r₀ : Fin N → ℝ} {r₁ : Fin N → EReal}
  {e : ℝ × ℝ}

theorem ordConnected_side {s r₀ : ℝ} {r₁ : EReal} (hs : s = 1 ∨ s = -1) :
    (side s r₀ r₁).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  rcases hs with rfl | rfl
  · exact (Exhaust.ordConnected_seg _ _).out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · exact (Exhaust.ordConnected_seg _ _).out hy hx ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- The bin `e` has observations in two regions. -/
def Two (s r₀ : Fin N → ℝ) (r₁ : Fin N → EReal) (X : Fin n → ℝ) (p : Fin N × Fin N)
    (e : ℝ × ℝ) : Prop :=
  p.1 ≠ p.2 ∧ ∃ a b, X a ∈ Ico e.1 e.2 ∧ X b ∈ Ico e.1 e.2 ∧ X a ∈ side (s p.1) (r₀ p.1) (r₁ p.1) ∧
    X b ∈ side (s p.2) (r₀ p.2) (r₁ p.2) ∧ X a < X b

/-- At most one bin leads from one given region to another one. -/
theorem two_le (hB : LineFit X B) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hd : Pairwise fun i j => Disjoint (side (s i) (r₀ i) (r₁ i)) (side (s j) (r₀ j) (r₁ j))) :
    (by classical exact (B.filter fun e => ∃ p, Two s r₀ r₁ X p e).card : ℕ) ≤ N * N := by
  classical
  have h1 : (B.filter fun e => ∃ p, Two s r₀ r₁ X p e) ⊆
      Finset.univ.biUnion fun p => B.filter (Two s r₀ r₁ X p) := fun e he => by
    obtain ⟨h1, p, h2⟩ := Finset.mem_filter.1 he
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, Finset.mem_filter.2 ⟨h1, h2⟩⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ 1 fun p _ => ?_).trans
    (by simp))
  -- of two such bins the left one has a point of the second region between two of the first
  have key {e d : ℝ × ℝ} (he : Two s r₀ r₁ X p e) (hd' : Two s r₀ r₁ X p d) : ¬e.2 ≤ d.1 := by
    intro h
    obtain ⟨h0, a, b, a1, b1, a2, b2, ab⟩ := he
    obtain ⟨-, a', -, a1', -, a2', -⟩ := hd'
    exact disjoint_left.1 (hd h0) ((ordConnected_side (hs _)).out a2 a2'
      ⟨ab.le, (b1.2.trans_le (h.trans a1'.1)).le⟩) b2
  refine Finset.card_le_one.2 fun e he d hd' => ?_
  obtain ⟨he, h1⟩ := Finset.mem_filter.1 he
  obtain ⟨hd', h2⟩ := Finset.mem_filter.1 hd'
  rcases hB.sep e he d hd' with h | h | h
  · exact h
  · exact (key h1 h2 h).elim
  · exact (key h2 h1 h).elim

/-- The number of regions that count the bin. -/
def hits (s r₀ : Fin N → ℝ) (r₁ : Fin N → EReal) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i => Ends (s i) (r₀ i) (r₁ i) X e).card

theorem hits_le (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hd : Pairwise fun i j => Disjoint (side (s i) (r₀ i) (r₁ i)) (side (s j) (r₀ j) (r₁ j))) :
    hits s r₀ r₁ X e ≤ 2 := by
  classical
  have h1 (σ : ℝ) (hσ : σ ≠ 0) :
      (Finset.univ.filter fun i => s i = σ ∧ Ends (s i) (r₀ i) (r₁ i) X e).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    obtain ⟨-, hi, a, a1, a2, a3⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, hj, b, b1, b2, b3⟩ := Finset.mem_filter.1 hj
    by_contra hij
    have h2 := a3 b b1
    have h3 := b3 a a1
    rw [hi] at h2
    rw [hj] at h3
    rw [mul_left_cancel₀ hσ (le_antisymm h3 h2)] at a2
    exact disjoint_left.1 (hd hij) a2 b2
  refine (Finset.card_le_card (t := (Finset.univ.filter fun i => s i = 1 ∧
    Ends (s i) (r₀ i) (r₁ i) X e) ∪ Finset.univ.filter fun i => s i = -1 ∧
      Ends (s i) (r₀ i) (r₁ i) X e) fun i hi => ?_).trans ((Finset.card_union_le _ _).trans
        (add_le_add (h1 1 one_ne_zero) (h1 (-1) (by norm_num))))
  have h2 := (Finset.mem_filter.1 hi).2
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  exact (hs i).imp (fun h => ⟨Finset.mem_univ _, h, h2⟩) fun h => ⟨Finset.mem_univ _, h, h2⟩

/-- A bin with all observations in one region is counted once. -/
theorem hits_one
    (hd : Pairwise fun i j => Disjoint (side (s i) (r₀ i) (r₁ i)) (side (s j) (r₀ j) (r₁ j)))
    (he : ∃ i, X i ∈ Ico e.1 e.2)
    (h1 : ¬∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ (⋃ i, side (s i) (r₀ i) (r₁ i))ᶜ)
    (h2 : ¬∃ p, Two s r₀ r₁ X p e) : hits s r₀ r₁ X e = 1 := by
  classical
  push Not at h1 h2
  have h1 (i) (hi : X i ∈ Ico e.1 e.2) : ∃ j, X i ∈ side (s j) (r₀ j) (r₁ j) := by
    simpa using h1 i hi
  obtain ⟨a, ha⟩ := he
  obtain ⟨i, hi⟩ := h1 a ha
  have hall (b) (hb : X b ∈ Ico e.1 e.2) : X b ∈ side (s i) (r₀ i) (r₁ i) := by
    obtain ⟨j, hj⟩ := h1 b hb
    by_cases hij : i = j
    · rwa [hij]
    rcases lt_trichotomy (X a) (X b) with h | h | h
    · exact (h2 (i, j) ⟨hij, a, b, ha, hb, hi, hj, h⟩).elim
    · rwa [← h]
    · exact (h2 (j, i) ⟨Ne.symm hij, b, a, hb, ha, hj, hi, h⟩).elim
  refine Finset.card_eq_one.2 ⟨i, ?_⟩
  ext j
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, b, b1, b2, -⟩
    by_contra hij
    exact disjoint_left.1 (hd hij) b2 (hall b b1)
  · rintro rfl
    obtain ⟨b, hb, h3⟩ := Finset.exists_max_image (Finset.univ.filter fun k => X k ∈ Ico e.1 e.2)
      (fun k => s j * X k) ⟨a, by simpa using ha⟩
    have hb := (Finset.mem_filter.1 hb).2
    exact ⟨Finset.mem_univ _, b, hb, hall b hb, fun k hk =>
      h3 k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)⟩

/-- **All bins and the bins of the regions**, for all sizes at once. -/
theorem region_count (hB : LineFit X B) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hd : Pairwise fun i j => Disjoint (side (s i) (r₀ i) (r₁ i)) (side (s j) (r₀ j) (r₁ j)))
    (K : ℕ) : ∑ k ∈ Finset.range K, |(sizeCount X B (k + 1) : ℝ) -
        ∑ i, (endIn (s i) (r₀ i) (r₁ i) X B (k + 1) : ℝ)| ≤
      meets X B (⋃ i, side (s i) (r₀ i) (r₁ i))ᶜ + (N : ℝ) * N := by
  classical
  set W := (⋃ i, side (s i) (r₀ i) (r₁ i))ᶜ
  let bad : Bins := meetBins X B W ∪ B.filter fun e => ∃ p, Two s r₀ r₁ X p e
  let size (e : ℝ × ℝ) (k : ℕ) : Prop := (n : ℝ) * sampleMass X e.1 e.2 = k
  have h1 (k : ℕ) : (sizeCount X B (k + 1) : ℝ) -
      ∑ i, (endIn (s i) (r₀ i) (r₁ i) X B (k + 1) : ℝ) =
        ∑ e ∈ B, if size e (k + 1) then 1 - (hits s r₀ r₁ X e : ℝ) else 0 := by
    have e1 (i) : (endIn (s i) (r₀ i) (r₁ i) X B (k + 1) : ℝ) = ∑ e ∈ B,
        if size e (k + 1) then (if Ends (s i) (r₀ i) (r₁ i) X e then (1 : ℝ) else 0) else 0 := by
      simp only [endIn, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ← ite_and, size]
    simp only [e1]
    rw [Finset.sum_comm, sizeCount, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : size e (k + 1)
    · simp only [h, ite_true, hits, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, show (n : ℝ) * sampleMass X e.1 e.2 = (k + 1 : ℕ) from h]
    · simp only [h, ite_false, Finset.sum_const_zero,
        show ¬(n : ℝ) * sampleMass X e.1 e.2 = (k + 1 : ℕ) from h, Nat.cast_zero, sub_zero]
  have h2 (k : ℕ) (e) (he : e ∈ B) : |if size e (k + 1) then 1 - (hits s r₀ r₁ X e : ℝ) else 0| ≤
      if e ∈ bad then (if size e (k + 1) then 1 else 0) else 0 := by
    by_cases h : size e (k + 1)
    swap
    · simp [h]
    simp only [h, ite_true]
    have h3 : ∃ i, X i ∈ Ico e.1 e.2 := by
      rw [← OracleCount.sampleMass_pos]
      refine pos_of_mul_pos_right (a := (n : ℝ)) ?_ n.cast_nonneg
      rw [show (n : ℝ) * sampleMass X e.1 e.2 = (k + 1 : ℕ) from h]
      positivity
    split_ifs with hb
    · have h4 : (hits s r₀ r₁ X e : ℝ) ≤ 2 := by exact_mod_cast hits_le hs hd
      rw [abs_le]
      constructor <;> linarith [(hits s r₀ r₁ X e).cast_nonneg (α := ℝ)]
    · rw [Finset.mem_union, not_or] at hb
      rw [hits_one hd h3 (fun h => hb.1 (OracleCount.mem_meetBins.2 ⟨he, h⟩))
        fun h => hb.2 (Finset.mem_filter.2 ⟨he, h⟩)]
      simp
  have h3 (e) : ∑ k ∈ Finset.range K, (if size e (k + 1) then (1 : ℝ) else 0) ≤ 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
    refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun k hk j hj => ?_)
    have a1 := (Finset.mem_filter.1 hk).2
    have a2 := (Finset.mem_filter.1 hj).2
    have := Nat.cast_injective (R := ℝ) (a1.symm.trans a2)
    omega
  calc _ ≤ ∑ k ∈ Finset.range K, ∑ e ∈ B,
        if e ∈ bad then (if size e (k + 1) then (1 : ℝ) else 0) else 0 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [h1]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (h2 k))
    _ = ∑ e ∈ B, if e ∈ bad then
          ∑ k ∈ Finset.range K, (if size e (k + 1) then (1 : ℝ) else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ e ∈ B, if e ∈ bad then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun e _ => ?_
        split_ifs
        · exact h3 e
        · exact le_rfl
    _ ≤ (bad.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
        exact Nat.cast_le.2 (Finset.card_le_card fun e he => (Finset.mem_filter.1 he).2)
    _ ≤ _ := by
        exact_mod_cast (Finset.card_union_le _ _).trans (add_le_add le_rfl (two_le hB hs hd))

end TameBins.Sparse.Step
