module
public import GridCounts.StableMarkStep
import Mathlib.Tactic

/-! # Product bound for paths with marked turns

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. The reserve passed between successive turns telescopes.
A single factor of t³ pays for the final width, and each mark
contributes a factor of a.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Real Finset

variable {x : ℕ → ℝ} {t a z : ℝ} {P : Finset ℕ} {n j : ℕ}

private theorem mark_reserve (ht : 0 < t) (hz : 0 < z) :
    (1+z)^2 ≤ t^3*10*((1+z)^6*markMass t z) := by
  have hs : 1 ≤ (1+z)^2 := one_le_pow₀ (by linarith)
  have he : t^3*10*((1+z)^6*markMass t z) = (1+z)^2*(10*(1+z)^2*(1+1/√z)) := by
    unfold markMass
    field_simp
  rw [he]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hs)
      (le_add_of_nonneg_right (by positivity)))

private theorem mark_prod_aux (ht : 0 < t) (ha : 0 < a) (P : Finset ℕ)
    (hx : ∀ i < n+1, x i < x (i+1)) :
    (∏ i ∈ range n, 2*markBound t a P x i*√(x (i+2)-x (i+1))) ≤
      (∏ i ∈ range n, 10 * (if i ∈ P then a else 1) *
        ((1+markWidth t x i)^6 * markMass t (markWidth t x i))) *
        (1+markWidth t x n)^2 := by
  induction n with
  | zero =>
    simpa using one_le_pow₀ (n := 2) (le_add_of_nonneg_right (markWidth_pos ht (hx 0 (by omega))).le)
  | succ n ih =>
    rw [prod_range_succ,prod_range_succ]
    have h₀ := hx n (by omega)
    have h₁ := hx (n+1) (by omega)
    have h₂ := markBound_pos (P := P) ht ha h₀ h₁
    refine (mul_le_mul_of_nonneg_right (ih fun i hi => hx i (by omega)) (by positivity)).trans ?_
    conv_lhs => rw [mul_assoc]
    conv_rhs => rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left (markBound_step ht ha P h₀ h₁)
    refine prod_nonneg fun i hi => ?_
    have hz := markWidth_pos ht (hx i (by have := Finset.mem_range.mp hi; omega))
    have hm := markMass_pos ht hz
    split <;> positivity

theorem markBound_prod (ht : 0 < t) (ha : 0 < a) (hj : 1 ≤ j)
    (hx : ∀ i < j, x i < x (i+1)) (hp : P ⊆ range (j-1)) :
    (∏ i ∈ range (j-1), 2*markBound t a P x i*√(x (i+2)-x (i+1))) ≤
      t^3 * 10^j * a^P.card * ∏ i ∈ range j,
        ((1+markWidth t x i)^6 * markMass t (markWidth t x i)) := by
  obtain _|n := j
  · omega
  simp only [Nat.add_sub_cancel] at hp ⊢
  have hprod : (∏ i ∈ range n, if i ∈ P then a else 1) = a^P.card := by
    rw [← prod_filter,show (range n).filter (· ∈ P) = P by
      ext i; exact mem_filter.trans (and_iff_right_of_imp (fun h => hp h)),prod_const]
  refine (mark_prod_aux ht ha P hx).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_range,hprod]
  have hpos : 0 ≤ ∏ i ∈ range n, ((1+markWidth t x i)^6 * markMass t (markWidth t x i)) := by
    refine prod_nonneg fun i hi => ?_
    have hz := markWidth_pos ht (hx i (by have := Finset.mem_range.mp hi; omega))
    have hm := markMass_pos ht hz
    positivity
  refine (mul_le_mul_of_nonneg_left
    (mark_reserve ht (markWidth_pos ht (hx n (by omega)))) (by positivity)).trans_eq ?_
  rw [pow_succ,prod_range_succ]
  ring

end OracleCount.GridCone
