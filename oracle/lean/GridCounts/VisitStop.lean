module
public import GridCounts.Visited
import Mathlib.Tactic

/-! # Dyadic stopping inside a single block

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Restrict the
unit-energy stopping rule to a subtree. A stopping interval above the
root is replaced by the root. At most 1+2E nodes remain per generation,
even when the block itself is very short.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def descendants (k j : ℕ) := Finset.Ico (k*2^j) ((k+1)*2^j)

theorem descendants_card (k j : ℕ) : (descendants k j).card = 2^j := by
  simp [descendants,Nat.add_mul]

theorem mem_descendants {i k j : ℕ} : i ∈ descendants k j ↔ i/2^j = k := by
  have h : 0 < (2:ℕ)^j := by positivity
  rw [descendants,Finset.mem_Ico,← Nat.le_div_iff_mul_le h,← Nat.div_lt_iff_lt_mul h]
  omega

theorem descendant_lt {d i k j : ℕ} (hk : k < 2^d) (hi : i ∈ descendants k j) :
    i < 2^(d+j) := by
  rw [pow_add,← Nat.div_lt_iff_lt_mul (by positivity),mem_descendants.mp hi]
  exact hk

theorem cellOf_eq {d k : ℕ} {y : ℝ} (hy : y ∈ Ioc (left d k) (right d k)) :
    cellOf d y = k := by
  have hx := cellOf_mem (N := d) ((left_nonneg _ _).trans_lt hy.1)
  have h₁ := (left_mono d).lt_iff_lt.mp (hx.1.trans_le hy.2)
  have h₂ := (left_mono d).lt_iff_lt.mp (hy.1.trans_le hx.2)
  omega

theorem ancestor_mem {d k j i : ℕ} {y : ℝ} (hy : y ∈ Ioc (left (d+j) i) (right (d+j) i))
    (hi : i ∈ descendants k j) : y ∈ Ioc (left d k) (right d k) := by
  have hp := (left_nonneg _ _).trans_lt hy.1
  have he := cellOf_div (N := d+j) (j := j) (by omega) hp
  rw [cellOf_eq hy,mem_descendants.mp hi,Nat.add_sub_cancel] at he
  rw [he]
  exact cellOf_mem hp

theorem visit_stop {v : ℝ → ℝ} {E : ℝ} {d k : ℕ}
    (hv : HasEnergyOn v 0 1 E) (hk : k < 2^d) (m : ℕ) :
    ∃ s : ℕ → Finset ℕ,
      (∀ j ≤ m, s j ⊆ descendants k j) ∧
      (∀ j ≤ m, ((s j).card:ℝ) ≤ 1+2*E) ∧
      (∀ j ≤ m, ∀ i ∈ s j, j = m ∨
        HasEnergyOn v (left (d+j) i) (right (d+j) i) 1) ∧
      ∀ y ∈ Ioc (left d k) (right d k), ∃ j ≤ m, ∃ i ∈ s j,
        y ∈ Ioc (left (d+j) i) (right (d+j) i) := by
  obtain ⟨u,hcard,hpass,hcov⟩ := energy_stopping hv 0 (d+m)
  have edge (r i) : left r i + width r = right r i := by
    rw [← right_sub_left,add_sub_cancel]
  simp only [zero_add,pow_zero,edge] at hcard hpass hcov
  let s (j : ℕ) := (descendants k j).filter fun i =>
    if j = 0 then j = m ∨ HasEnergyOn v (left d i) (right d i) 1
    else i ∈ (u (d+j)).image Fin.val
  refine ⟨s,fun _ _ => Finset.filter_subset _ _,?_,?_,?_⟩
  · intro j hj
    by_cases hj' : j = 0
    · subst j
      have h : (s 0).card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp [descendants_card])
      exact (Nat.cast_le_one.mpr h).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) hv.nonneg))
    · have h : s j ⊆ (u (d+j)).image Fin.val := fun _ hi => by
        simpa only [ite_eq_right hj'] using (Finset.mem_filter.mp hi).2
      exact (Nat.cast_le.mpr ((Finset.card_le_card h).trans Finset.card_image_le)).trans
        (hcard _ (by omega))
  · intro j hj i hi
    have h := (Finset.mem_filter.mp hi).2
    split at h
    · subst j
      exact h
    obtain ⟨i,hu,rfl⟩ := Finset.mem_image.mp h
    exact (hpass _ (by omega : d+j ≤ d+m) i hu).imp_left (by omega)
  · intro y hy
    have hp := (left_nonneg _ _).trans_lt hy.1
    obtain ⟨r,hr,i,hi,hy'⟩ := hcov y ⟨hp,hy.2.trans (right_le hk)⟩
    rcases le_or_gt r d with h|h
    · refine ⟨0,Nat.zero_le _,k,Finset.mem_filter.mpr ⟨by simp [mem_descendants],?_⟩,hy⟩
      rw [ite_eq_left rfl]
      rcases hpass _ hr _ hi with he|he
      · exact Or.inl (by omega)
      have ht := (compare_cells h i k).resolve_right
        (not_or.mpr ⟨(hy.1.trans_le hy'.2).not_ge,(hy'.1.trans_le hy.2).not_ge⟩)
      exact Or.inr (he.mono ht.1 ht.2 le_rfl)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h.le
      have hj : j ≠ 0 := by omega
      have he := cellOf_div (N := d+j) (j := j) (by omega) hp
      rw [cellOf_eq hy',Nat.add_sub_cancel,cellOf_eq hy] at he
      exact ⟨j,by omega,i,Finset.mem_filter.mpr ⟨mem_descendants.mpr he,
        by rw [ite_eq_right hj]; exact Finset.mem_image_of_mem _ hi⟩,hy'⟩

end OracleCount.GridCone
