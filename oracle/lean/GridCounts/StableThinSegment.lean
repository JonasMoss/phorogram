module
public import GridCounts.StableThinTurn
import Mathlib.Tactic

/-! # Summing the two neighbouring surpluses

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Each regular added knot pays from the left endpoint of its
incoming edge and the right endpoint of its outgoing edge. These
charges use each term of the refinement estimate at most once.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open scoped Classical

variable {W : ℝ → ℝ} {y : ℕ → ℝ} {s d : ℝ} {a b : ℕ}

theorem thin_segment (I : Finset ℕ) (hs : 0 < s) (hab : a ≤ b) (hp : y a < y b)
    (hy : ∀ k ∈ Finset.Ico a b, y k < y (k+1))
    (he : ∀ k, a ≤ k → k ≤ b → 0 ≤ splitSurplus W (y a) (y b) (y k))
    (hI : ∀ i ∈ I, a ≤ i ∧ i+2 ≤ b ∧ s ≤ y (i+1)-y i ∧ s ≤ y (i+2)-y (i+1) ∧
      |edgeTurn W (y i) (y (i+1)) (y (i+2))|+d ≤ (y (i+2)-y i)/2) :
    ∑ _i ∈ I, s^2*d ≤ pathCost (fee W id 0) y a b - fee W id 0 (y a) (y b) := by
  let e (k : ℕ) := splitSurplus W (y a) (y b) (y k)
  let L (k : ℕ) := (y (k+1)-y k)*e k
  let R (k : ℕ) := (y (k+1)-y k)*e (k+1)
  have h₁ (i) (hi : i ∈ I) : s^2*d ≤ L i + R (i+1) := by
    obtain ⟨ha,hb,hl,hr,ht⟩ := hI i hi
    exact thin_surplus hs hl hr (he i ha (by omega)) (he _ (by omega) (by omega))
      (he _ (by omega) hb) ht
  have h₂ : I ⊆ Finset.Ico a b := by
    intro i hi
    obtain ⟨ha,hb,_⟩ := hI i hi
    exact Finset.mem_Ico.mpr ⟨ha,by omega⟩
  have h₃ : I.image Nat.succ ⊆ Finset.Ico a b := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨ha,hb,_⟩ := hI i hi
    exact Finset.mem_Ico.mpr ⟨by omega,hb⟩
  have hl : (∑ i ∈ I, L i) ≤ ∑ k ∈ Finset.Ico a b, L k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg h₂ fun k hk _ => ?_
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hk
    exact mul_nonneg (sub_nonneg.mpr (hy k hk).le) (he k ha hb.le)
  have hr : (∑ i ∈ I, R (i+1)) ≤ ∑ k ∈ Finset.Ico a b, R k := by
    rw [← Finset.sum_image (f := R) Nat.succ_injective.injOn]
    refine Finset.sum_le_sum_of_subset_of_nonneg h₃ fun k hk _ => ?_
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hk
    exact mul_nonneg (sub_nonneg.mpr (hy k hk).le) (he _ (by omega) hb)
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add hl hr).trans ?_
  rw [← Finset.sum_add_distrib]
  refine le_trans ?_ (splitSurplus_path hab W hy rfl rfl hp)
  refine Finset.sum_le_sum fun k hk => ?_
  unfold L R e
  rw [← mul_add]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hy k hk).le))

end OracleCount.GridCone
