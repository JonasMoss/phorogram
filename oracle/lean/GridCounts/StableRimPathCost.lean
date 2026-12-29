module
public import GridCounts.StableRimProduct
public import GridCounts.StableRimPathSum
import Mathlib.Tactic

/-! # Joint cost of a path with large total threshold

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
An exponential factor with exponent minus the total threshold pays for
the width budget. A second factor pays for the individual thresholds.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {t u K a : ℝ} {Q : ℕ → BinTest} {j : ℕ} {x y : ℕ → ℝ} {N : ℕ → ℕ}

def rimPathTest (Q : ℕ → BinTest) (t a K : ℝ) (j : ℕ) (N : ℕ → ℕ)
    (x : ℕ → ℝ) (p : Path × Path) : Prop :=
  markBudget t x j ≤ K*t ∧ (30*K+1)*t ≤ ((∑ i ∈ range (j-1), N i:ℕ):ℝ) ∧
    linePath p ∈ rimPrefix Q x (markBound t a ∅ x) N (j-1)

private theorem power_bound (hK : 0 < K) (ha : a = markCut K (30*K+1)) (m n : ℕ) :
    (2:ℝ)^m / (exp 3)^n ≤ a^n * (2^m*(1/2:ℝ)^n) := by
  have h : 0 < 30*K+1 := by positivity
  have h₁ : a = exp (-1) := by
    rw [ha,markCut,neg_div,div_self h.ne']
  have h₂ : 1/exp 3 ≤ a*(1/2) := by
    rw [h₁,div_le_iff₀ (exp_pos _)]
    have he := Real.add_one_le_exp 2
    rw [mul_right_comm,← exp_add]
    norm_num
    linarith only [he]
  have hp := pow_le_pow_left₀ (by positivity) h₂ n
  rw [div_pow,one_pow,mul_pow] at hp
  rw [mul_left_comm,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem rimPath_cost (ht : 0 < t) (hq : ∀ n, SideRule (2/(exp 3)^n) (Q n))
    (hK : 0 < K) (ha : a = markCut K (30*K+1)) (hj : 1 ≤ j)
    (hx : ∀ i < j, x i < x (i+1)) (N : ℕ → ℕ) :
    lineLaw.real {p | rimPathTest Q t a K j N x p} ≤
      t^3 * exp (-12*K*t-t) * (2^(j-1)*(1/2:ℝ)^(∑ i ∈ range (j-1), N i)) *
        ∏ i ∈ range j, markBoost t a (markWidth t x i) := by
  have ha' : 0 < a := ha.symm ▸ exp_pos _
  by_cases h : ∃ p, rimPathTest Q t a K j N x p
  · obtain ⟨p,hk,hm,_⟩ := h
    have hs (i : ℕ) (hi : i < j-1) : 0 ≤ markBound t a ∅ x i :=
      (markBound_pos ht ha' (hx i (by omega)) (hx (i+1) (by omega))).le
    refine le_trans (measureReal_mono (fun _ h => h.2.2)) ((rim_product hq hx hs N).trans ?_)
    have hn := markBound_prod ht ha' hj hx (empty_subset (range (j-1)))
    rw [Finset.card_empty,pow_zero,mul_one] at hn
    have hp := power_bound hK ha (j-1) (∑ i ∈ range (j-1), N i)
    refine (mul_le_mul hn hp (by positivity) (le_trans
      (prod_nonneg fun i hi => mul_nonneg (mul_nonneg (by norm_num) (hs i (mem_range.mp hi)))
        (sqrt_nonneg _)) hn)).trans ?_
    let P := range (∑ i ∈ range (j-1), N i)
    have hM := mark_mass_bound ht (by positivity : 0 < 30*K+1) hK ha hx hk
      (P:=P) ((show (30*K+1)*t ≤ (P.card:ℝ) by simpa [P] using hm).trans
        (Nat.cast_le.mpr (Nat.le_add_right _ _)))
    rw [show P.card = ∑ i ∈ range (j-1), N i from card_range _] at hM
    rw [← mul_assoc,mul_right_comm (t^3 * 10^j),mul_right_comm (t^3 * exp _)]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  · rw [show {p | rimPathTest Q t a K j N x p} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr (not_exists.mp h),measureReal_empty]
    exact mul_nonneg (by positivity) (prod_nonneg fun i hi =>
      (markBoost_pos ht ha' (markWidth_pos ht (hx i (mem_range.mp hi)))).le)

end OracleCount.GridCone
