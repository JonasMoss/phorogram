module
public import GridCounts.Tree
import Mathlib.Tactic

/-! # Summing the weights of dyadic subtrees

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The empty leaf set contributes one. Every nonempty leaf set determines
a pair of child sets and pays an additional factor of 1/8 for the root.
-/

open Finset
@[expose] public section
namespace OracleCount.GridCone

private theorem subtree_sum (h k : ℕ) (A : Finset ℕ) (hk : ∀ l ∈ A, l/2^h = k) :
    ∑ I ∈ A.powerset, (1/8:ℝ)^(nodes h I) ≤ 2 := by
  induction h generalizing k A with
  | zero =>
    have ha : A.card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => ?_
      simpa using (hk a ha).trans (hk b hb).symm
    refine (sum_le_card_nsmul _ _ 1 (fun I _ => pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    rw [nsmul_eq_mul,mul_one,card_powerset]
    exact_mod_cast (show 2^A.card ≤ (2:ℕ) by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  | succ h ih =>
    let L (I : Finset ℕ) := I.filter fun l => l/2^h = 2*k
    let R (I : Finset ℕ) := I.filter fun l => l/2^h = 2*k+1
    let F (I : Finset ℕ) := (L I,R I)
    have hrec (I) (hi : I ∈ A.powerset.erase ∅) : (F I).1 ∪ (F I).2 = I := by
      ext l
      simp only [F,L,R,mem_union,mem_filter,← and_or_left]
      refine ⟨fun h => h.1,fun hl => ⟨hl,?_⟩⟩
      have := hk l (mem_powerset.mp (mem_erase.mp hi).2 hl)
      rw [pow_succ,← Nat.div_div_eq_div_mul] at this
      omega
    have hpair :
        ∑ I ∈ A.powerset.erase ∅, (1/8:ℝ)^(nodes (h+1) I) ≤
        ∑ p ∈ (L A).powerset ×ˢ (R A).powerset,
          (1/8:ℝ) * ((1/8:ℝ)^(nodes h p.1) * (1/8:ℝ)^(nodes h p.2)) := by
      refine sum_le_sum_of_injOn F ?_ ?_ ?_ (fun _ _ _ => by positivity)
      · intro I hi J hj he
        exact (hrec I hi).symm.trans ((congrArg (fun p => p.1 ∪ p.2) he).trans (hrec J hj))
      · intro p hp
        obtain ⟨I,hi,rfl⟩ := mem_image.mp hp
        have hs := mem_powerset.mp (mem_erase.mp hi).2
        exact mem_product.mpr ⟨mem_powerset.mpr (filter_subset_filter _ hs),
          mem_powerset.mpr (filter_subset_filter _ hs)⟩
      · intro I hi
        have hn := ne_empty_iff_nonempty.mp (mem_erase.mp hi).1
        refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (nodes_split (h := h) k hn)).trans ?_
        rw [pow_add,pow_add,pow_one,mul_assoc]
    rw [← mul_sum,sum_product] at hpair
    have hL := ih (2*k) (L A) fun l hl => (mem_filter.mp hl).2
    have hR := ih (2*k+1) (R A) fun l hl => (mem_filter.mp hl).2
    have hp := mul_le_mul hL hR (by positivity) (by norm_num)
    rw [sum_mul_sum] at hp
    rw [← add_sum_erase _ _ (empty_mem_powerset A),show nodes (h+1) ∅ = 0 by simp [nodes],pow_zero]
    linarith only [hpair,hp]

theorem cell_tree_sum (h : ℕ) :
    ∑ I ∈ (range (2^h)).powerset, (1/8:ℝ)^(nodes h I) ≤ 2 :=
  subtree_sum h 0 _ fun _ hl => Nat.div_eq_of_lt (mem_range.mp hl)

end OracleCount.GridCone
