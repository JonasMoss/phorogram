module
public import GridCounts.StableMarkCost
import Mathlib.Tactic

/-! # Gaussian cost of a prescribed skeleton

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Enlarge the turn threshold by a quadratic factor in each neighboring
width. Each width occurs at most twice, so its logarithmic budget
still controls the price of the enlargement.
-/

open Real MeasureTheory Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def visitTurnCap (t : ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  ((1+markWidth t x i)^2 * (1+markWidth t x (i+1))^2) * markBound t 1 ∅ x i

private theorem adjacent_prod_le {j : ℕ} (hj : 1 ≤ j) (f : ℕ → ℝ) (hf : ∀ i < j, 1 ≤ f i) :
    (∏ i ∈ range (j-1), f i * f (i+1)) ≤ (∏ i ∈ range j, f i)^2 := by
  obtain _|n := j
  · omega
  rw [Nat.add_sub_cancel,prod_mul_distrib,sq]
  have h₀ : 0 ≤ ∏ i ∈ range n, f i := prod_nonneg fun i hi =>
    zero_le_one.trans (hf i ((mem_range.mp hi).trans (Nat.lt_succ_self _)))
  have h₁ : 0 ≤ ∏ i ∈ range n, f (i+1) := prod_nonneg fun i hi =>
    zero_le_one.trans (hf _ (Nat.succ_lt_succ (mem_range.mp hi)))
  apply mul_le_mul _ _ h₁ (prod_nonneg fun i hi => zero_le_one.trans (hf i (mem_range.mp hi)))
  · rw [prod_range_succ]
    exact le_mul_of_one_le_right h₀ (hf n (by omega))
  rw [prod_range_succ']
  exact le_mul_of_one_le_right h₁ (hf 0 hj)

theorem visit_skeleton_cost {t K : ℝ} {j : ℕ} {x : ℕ → ℝ}
    (ht : 0 < t) (hK : 0 < K) (hj : 1 ≤ j)
    (hx : ∀ i < j, x i < x (i+1)) (hk : markBudget t x j ≤ K*t) :
    lineLaw.real {p | ∀ i < j-1,
      |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| ≤ visitTurnCap t x i} ≤
      t^3 * exp (15*K*t) * ∏ i ∈ range j, markBoost t 1 (markWidth t x i) := by
  have hs (i : ℕ) (hi : i < j-1) : 0 ≤ visitTurnCap t x i :=
    mul_nonneg (by positivity)
      (markBound_pos ht one_pos (hx i (by omega)) (hx (i+1) (by omega))).le
  refine (stable_slope hj hx hs).trans ?_
  have hp := markBound_prod ht one_pos hj hx (empty_subset (range (j-1)))
  simp only [one_pow,mul_one] at hp
  let f (i : ℕ) := (1+markWidth t x i)^2
  have hf (i : ℕ) :
      2*visitTurnCap t x i*√(x (i+2)-x (i+1)) =
        (f i * f (i+1))*(2*markBound t 1 ∅ x i*√(x (i+2)-x (i+1))) := by
    unfold visitTurnCap f
    ring
  simp_rw [hf]
  rw [prod_mul_distrib]
  refine (mul_le_mul_of_nonneg_left hp (prod_nonneg fun i _ => by unfold f; positivity)).trans ?_
  let S := ∑ i ∈ range j, log (1+markWidth t x i)
  let M := ∏ i ∈ range j, markBoost t 1 (markWidth t x i)
  have hM : 0 ≤ M := prod_nonneg fun i hi =>
    (markBoost_pos ht one_pos (markWidth_pos ht (hx i (mem_range.mp hi)))).le
  have he (n : ℕ) : (∏ i ∈ range j, (1+markWidth t x i)^n) = exp (n*S) := by
    unfold S
    rw [mul_sum,Real.exp_sum]
    refine prod_congr rfl fun i hi => ?_
    have hz := markWidth_pos ht (hx i (mem_range.mp hi))
    rw [Real.exp_natCast_mul,Real.exp_log (by positivity)]
  have hm : (∏ i ∈ range j, markMass t (markWidth t x i)) = M := by
    simp [M,markBoost]
  have h₁ : (∏ i ∈ range (j-1), f i * f (i+1)) ≤ exp (4*S) := by
    refine (adjacent_prod_le hj f (fun i hi => one_le_pow₀
      (le_add_of_nonneg_right (markWidth_pos ht (hx i hi)).le))).trans_eq ?_
    unfold f
    rw [he,← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  conv_lhs => rhs; rw [prod_mul_distrib,he,hm]
  push_cast
  calc
    _ = t^3 * ((∏ i ∈ range (j-1), f i * f (i+1)) * 10^j * exp (6*S)) * M := by ring
    _ ≤ t^3 * (exp (4*S) * exp (5*j) * exp (6*S)) * M := by
      have h₂ := mark_pow (b:=10) (by norm_num) (by norm_num) j
      gcongr
    _ ≤ _ := by
      rw [← exp_add,← exp_add]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr ?_) (by positivity)) hM
      change (j:ℝ) + S ≤ K*t at hk
      linarith only [hk,mul_pos hK ht,Nat.cast_nonneg (α:=ℝ) j]

end OracleCount.GridCone
