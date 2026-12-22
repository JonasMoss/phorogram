module

public import Count.Dyadic

/-! Dyadic stopping at unit energy, with a deterministic depth cap. -/

open Set OracleCount.Dyadic
open scoped Classical

noncomputable section
@[expose] public section
namespace OracleCount

variable {E : ℝ} {v : ℝ → ℝ}

/-- Disjoint intervals that fail the unit test each consume at least one
unit of energy, as witnessed by a finite family of increments. -/
theorem HasEnergyOn.failing_card {ι : Type} [Fintype ι] {s t : ι → ℝ}
    (hv : HasEnergyOn v 0 1 E) (h : DisjointIntervals 0 1 s t)
    (hf : ∀ i, ¬ HasEnergyOn v (s i) (t i) 1) : (Fintype.card ι : ℝ) ≤ E := by
  have hw (i : ι) : ∃ (κ : Type) (_ : Fintype κ) (p q : κ → ℝ),
      DisjointIntervals (s i) (t i) p q ∧
      1 < ∑ j, (v (q j) - v (p j)) ^ 2 / (q j - p j) := by
    by_contra! hn
    exact hf i ⟨zero_le_one, fun {κ} inst {p q} hpq => hn κ inst p q hpq⟩
  choose κ F p q hd he using hw
  let P (z : Σ i, κ i) := p z.1 z.2
  let Q (z : Σ i, κ i) := q z.1 z.2
  have hu : DisjointIntervals 0 1 P Q := by
    refine ⟨fun z => (h.left _).trans ((hd z.1).left z.2),
      fun z => (hd z.1).lt z.2,
      fun z => ((hd z.1).right z.2).trans (h.right _), ?_⟩
    rintro ⟨i,a⟩ ⟨j,b⟩ hne
    by_cases hij : i = j
    · subst j
      exact (hd i).sep (show a ≠ b from fun e => hne (by cases e; rfl))
    · exact (h.sep hij).imp
        (fun ht => ((hd i).right a).trans (ht.trans ((hd j).left b)))
        (fun ht => ((hd j).right b).trans (ht.trans ((hd i).left a)))
  have hb := hv.bound hu
  rw [Fintype.sum_sigma] at hb
  apply le_trans _ hb
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (he i).le)

/-- A version of level coverage with the right endpoint included. -/
theorem Dyadic.level_covers_Ioc (d : ℕ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    ∃ k < 2 ^ d, x ∈ Ioc (left d k) (right d k) := by
  induction d with
  | zero => exact ⟨0, by simp, by simpa [right, left, width] using hx⟩
  | succ d ih =>
    obtain ⟨k,hk,hl,hr⟩ := ih
    have hl' : left (d+1) (k*2) = left d k := by
      unfold left
      rw [width_succ d]
      push_cast
      ring
    have hr' : right (d+1) (k*2+1) = right d k := by
      unfold right left
      rw [width_succ d]
      push_cast
      ring
    rw [pow_succ]
    rcases le_or_gt x (left (d+1) (k*2+1)) with h | h
    · exact ⟨k*2, by omega, by rw [hl']; exact hl, h⟩
    · exact ⟨k*2+1, by omega, h, by rw [hr']; exact hr⟩

private lemma child_card {d : ℕ} (hv : HasEnergyOn v 0 1 E)
    (s : Finset (Fin (2^(d+1))))
    (hs : ∀ i ∈ s, ¬ HasEnergyOn v (left d (i.val/2)) (right d (i.val/2)) 1) :
    (s.card : ℝ) ≤ 2 * E := by
  let c := s.image Fin.val
  let p := c.image (fun i => i/2)
  have h (k : ℕ) (hk : k ∈ p) : k < 2^d ∧ ¬ HasEnergyOn v (left d k) (right d k) 1 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨parent_valid l.isLt, hs l hl⟩
  have hb := hv.failing_card (level_intervals p (fun k hk => (h k hk).1))
    (fun i => (h i i.property).2)
  rw [Fintype.card_coe] at hb
  have hc : s.card ≤ 2 * p.card := by
    rw [← Finset.card_image_of_injective s Fin.val_injective]
    exact children_card c
  exact le_trans (by exact_mod_cast hc : (s.card:ℝ) ≤ 2*(p.card:ℝ))
    (mul_le_mul_of_nonneg_left hb (by norm_num))

private lemma stop_right (d i : ℕ) : left d i + width d = right d i := by
  rw [← right_sub_left d i, add_sub_cancel]

/-- Stop at the first cell with energy at most one, or at depth d+J.
At each positive refinement level only children of failing cells can occur. -/
theorem energy_stopping (hv : HasEnergyOn v 0 1 E) (d J : ℕ) :
    ∃ s : ∀ j : ℕ, Finset (Fin (2^(d+j))),
      (∀ j ≤ J, ((s j).card:ℝ) ≤ (2:ℝ)^d + 2*E) ∧
      (∀ j ≤ J, ∀ i ∈ s j, j = J ∨
        HasEnergyOn v (left (d+j) i) (left (d+j) i + width (d+j)) 1) ∧
      ∀ x ∈ Ioc (0:ℝ) 1, ∃ j ≤ J, ∃ i ∈ s j,
        x ∈ Ioc (left (d+j) i) (left (d+j) i + width (d+j)) := by
  let pass (j i : ℕ) := HasEnergyOn v (left (d+j) i) (right (d+j) i) 1
  let s (j : ℕ) := Finset.univ.filter fun i : Fin (2^(d+j)) =>
    (j = J ∨ pass j i) ∧ (j = 0 ∨ ¬ pass (j-1) (i.val/2))
  have hs (j : ℕ) (i : Fin (2^(d+j))) :
      i ∈ s j ↔ (j = J ∨ pass j i) ∧ (j = 0 ∨ ¬ pass (j-1) (i.val/2)) := by simp [s]
  refine ⟨s, ?_, ?_, ?_⟩
  · rintro (_|j) _
    · have hc : (s 0).card ≤ 2^d := by simpa using Finset.card_le_univ (s 0)
      exact le_trans (by exact_mod_cast hc : ((s 0).card:ℝ) ≤ 2^d)
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) hv.nonneg))
    · have hc := child_card (d := d+j) hv (s (j+1))
        (fun i hi => ((hs (j+1) i).mp hi).2.resolve_left (Nat.succ_ne_zero j))
      exact hc.trans (le_add_of_nonneg_left (by positivity))
  · intro j _ i hi
    rw [stop_right]
    exact ((hs j i).mp hi).1
  · intro x hx
    simp_rw [stop_right]
    have cover (j : ℕ) (hj : j ≤ J) (i : Fin (2^(d+j)))
        (hx' : x ∈ Ioc (left (d+j) i) (right (d+j) i)) (hp : j = J ∨ pass j i) :
        ∃ k ≤ J, ∃ l ∈ s k, x ∈ Ioc (left (d+k) l) (right (d+k) l) := by
      induction j with
      | zero => exact ⟨0, hj, i, (hs 0 i).mpr ⟨hp, Or.inl rfl⟩, hx'⟩
      | succ j ih =>
        by_cases hf : pass j (i.val/2)
        · exact ih (by omega) ⟨i.val/2, parent_valid i.isLt⟩
            (Ioc_subset_Ioc (parent_left (d+j) i) (parent_right _ _) hx') (Or.inr hf)
        · exact ⟨j+1, hj, i, (hs _ i).mpr ⟨hp, Or.inr hf⟩, hx'⟩
    obtain ⟨k, hk, hmem⟩ := Dyadic.level_covers_Ioc (d+J) hx
    exact cover J le_rfl ⟨k,hk⟩ hmem (Or.inl rfl)

end OracleCount
