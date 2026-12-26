module

public import Mathlib.Tactic

/-! # Two coordinate systems for a chain of midpoint constraints

The path has k edges and k+1 vertices. We use sums in place of midpoints
to keep the coordinates on the integer lattice. Every row can be doubled
and the resulting 2k+2 coordinates split into two injective projections.
-/
open Finset
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

abbrev ChainRow (k : ℕ) := Fin (k+1) ⊕ Fin k

variable {k : ℕ}

def chainRow (x : Fin (k+1) → ℤ) : ChainRow k → ℤ
  | .inl i => x i
  | .inr i => x i.castSucc + x i.succ

def chainAnchor : ChainRow k → Fin (k+1)
  | .inl i => i
  | .inr i => i.castSucc

/-- Vertex coordinates with the anchor replaced by the selected row. -/
def chainA (r : ChainRow k) (x : Fin (k+1) → ℤ) (i : Fin (k+1)) : ℤ :=
  if i = chainAnchor r then chainRow x r else x i

/-- The anchor followed by the edge sums. -/
def chainB (r : ChainRow k) (x : Fin (k+1) → ℤ) : Fin (k+1) → ℤ :=
  Fin.cons (α := fun _ => ℤ) (x (chainAnchor r)) (fun i => chainRow x (.inr i))

theorem chainA_injective (r : ChainRow k) : Function.Injective (chainA r) := by
  intro x y h
  have ha : chainRow x r = chainRow y r := by simpa [chainA] using congrFun h (chainAnchor r)
  have hb (i) (hi : i ≠ chainAnchor r) : x i = y i := by simpa [chainA,hi] using congrFun h i
  funext i
  by_cases hi : i = chainAnchor r
  · subst i
    rcases r with j | j
    · exact ha
    · have hh := hb j.succ (by simp [chainAnchor,Fin.ext_iff])
      simp only [chainRow,chainAnchor,hh] at ha ⊢
      exact add_right_cancel ha
  · exact hb i hi

theorem chainB_injective (r : ChainRow k) : Function.Injective (chainB r) := by
  intro x y h
  have ha : x (chainAnchor r) = y (chainAnchor r) := by simpa [chainB] using congrFun h 0
  have hb (i : Fin k) : x i.castSucc + x i.succ = y i.castSucc + y i.succ := by
    simpa [chainB,chainRow] using congrFun h i.succ
  have ht (j : Fin (k+1)) : x j = y j ↔ x 0 = y 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih]
      constructor <;> intro he <;> linarith [hb i]
  exact funext fun i => (ht i).mpr ((ht _).mp ha)

theorem chain_product {M : Type*} [CommMonoid M] (f : ℤ → M)
    (r : ChainRow k) (x : Fin (k+1) → ℤ) :
    (∏ i, f (chainA r x i)) * (∏ i, f (chainB r x i)) =
      f (chainRow x r) * ∏ j, f (chainRow x j) := by
  have hp : ∏ i, f (chainA r x i) =
      f (chainRow x r) * ∏ i ∈ univ.erase (chainAnchor r), f (x i) := by
    rw [← mul_prod_erase _ _ (mem_univ (chainAnchor r))]
    congr 1
    · simp [chainA]
    · exact prod_congr rfl fun i hi => by simp [chainA,(mem_erase.mp hi).1]
  rw [hp, Fin.prod_univ_succ (fun i => f (chainB r x i)), Fintype.prod_sum_type]
  simp only [chainB, Fin.cons_zero, Fin.cons_succ, chainRow]
  rw [← mul_prod_erase _ (fun i => f (x i)) (mem_univ (chainAnchor r))]
  ac_rfl

theorem chainRow_card (k : ℕ) : Fintype.card (ChainRow k) = 2*k + 1 := by
  simp [ChainRow]
  omega

theorem chain_product_all {M : Type*} [CommMonoid M] (f : ℤ → M) (x : Fin (k+1) → ℤ) :
    (∏ r : ChainRow k, (∏ i, f (chainA r x i)) * (∏ i, f (chainB r x i))) =
      (∏ j, f (chainRow x j))^(2*k+2) := by
  simp_rw [chain_product]
  rw [prod_mul_distrib, prod_const, card_univ, chainRow_card, pow_succ _ (2*k+1), mul_comm]

/-- Average over all doubled rows. The pointwise estimate allows the
subsequent sums to split into one-dimensional factors. -/
theorem chain_split (f g : ℤ → ℝ) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (hpow : ∀ z, g z ^ (2*k+2) = f z ^ (2*(2*k+1))) (x : Fin (k+1) → ℤ) :
    (∏ j, f (chainRow x j)) ≤
    ∑ r : ChainRow k, ((∏ i, g (chainA r x i)) + (∏ i, g (chainB r x i))) := by
  let S := ∑ r : ChainRow k, ((∏ i, g (chainA r x i)) + (∏ i, g (chainB r x i)))
  have ha (r : ChainRow k) : 0 ≤ ∏ i, g (chainA r x i) := prod_nonneg fun _ _ => hg _
  have hb (r : ChainRow k) : 0 ≤ ∏ i, g (chainB r x i) := prod_nonneg fun _ _ => hg _
  have hs : 0 ≤ S := sum_nonneg fun i _ => add_nonneg (ha i) (hb i)
  apply (pow_le_pow_iff_left₀ (prod_nonneg fun _ _ => hf _) hs
    (show 2*(2*k+1) ≠ 0 by omega)).mp
  calc
    _ = (∏ j, g (chainRow x j)) ^ (2*k+2) := by
      simp_rw [← prod_pow,hpow]
    _ = _ := (chain_product_all g x).symm
    _ ≤ ∏ _ : ChainRow k, S^2 := by
      apply prod_le_prod₀ (fun i _ => mul_nonneg (ha i) (hb i))
      intro i hi
      have h : (∏ j, g (chainA i x j)) + (∏ j, g (chainB i x j)) ≤ S :=
        single_le_sum (f := fun i => (∏ j, g (chainA i x j)) + (∏ j, g (chainB i x j)))
          (fun r _ => add_nonneg (ha r) (hb r)) hi
      rw [sq]
      exact mul_le_mul ((le_add_of_nonneg_right (hb i)).trans h)
        ((le_add_of_nonneg_left (ha i)).trans h) (hb i) hs
    _ = S^(2*(2*k+1)) := by rw [prod_const,card_univ,chainRow_card,pow_mul]

/-- If a row vanishes, double that row alone. -/
theorem chain_split_zero (f : ℤ → ℝ) (hf : f 0 = 1) (x : Fin (k+1) → ℤ)
    {r : ChainRow k} (hr : chainRow x r = 0) :
    (∏ j, f (chainRow x j)) ≤
      (∏ i, f (chainA r x i)^2) + (∏ i, f (chainB r x i)^2) := by
  rw [prod_pow,prod_pow]
  have h := chain_product f r x
  rw [hr,hf,one_mul] at h
  rw [← h]
  nlinarith [sq_nonneg ((∏ i, f (chainA r x i)) - ∏ i, f (chainB r x i)),
    sq_nonneg (∏ i, f (chainA r x i)),sq_nonneg (∏ i, f (chainB r x i))]

end OracleCount.PseudoRegular
