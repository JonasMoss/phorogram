module
public import GridCounts.StableMarkMass
public import GridCounts.StableMarkProduct
public import GridCounts.StableSlope
import Mathlib.Tactic

/-! # Cost of marking many small widths or constrained turns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A deterministic path can have large probability if many of its bins
are long. Retain their logarithmic cost and sum over the widths later.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

open Finset

variable {t a K ε : ℝ} {x : ℕ → ℝ} {j : ℕ} {P : Finset ℕ}

def markTiny (t a : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (range j).filter fun i => markWidth t x i ≤ a^2

def markCut (K ε : ℝ) := exp (- (30*K+1)/ε)

theorem markBudget_ge (ht : 0 < t) (hx : ∀ i < j, x i < x (i+1)) :
    (j:ℝ) ≤ markBudget t x j := by
  refine le_add_of_nonneg_right (sum_nonneg fun i hi => log_nonneg ?_)
  exact le_add_of_nonneg_right (markWidth_pos ht (hx i (mem_range.mp hi))).le

private theorem mass_eq (ha : 0 < a) (z : ℝ) :
    markMass t z = (if z ≤ a^2 then a else 1) * markBoost t a z := by
  unfold markBoost
  split <;> field_simp

private theorem mass_product (ht : 0 < t) (ha : 0 < a) (hx : ∀ i < j, x i < x (i+1)) :
    (∏ i ∈ range j, ((1+markWidth t x i)^6 * markMass t (markWidth t x i))) =
      exp (6 * ∑ i ∈ range j, log (1+markWidth t x i)) * (a^(markTiny t a x j).card *
        ∏ i ∈ range j, markBoost t a (markWidth t x i)) := by
  rw [prod_mul_distrib,mul_sum,Real.exp_sum]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have := markWidth_pos ht (hx i (mem_range.mp hi))
    rw [show (6:ℝ) = ↑(6:ℕ) by norm_num,Real.exp_natCast_mul,Real.exp_log (by positivity)]
  · simp_rw [mass_eq ha]
    rw [prod_mul_distrib,← prod_filter,prod_const]
    rfl

theorem mark_pow {b : ℝ} (hb : b ≤ 32) (hb₀ : 0 ≤ b) (j : ℕ) :
    b^j ≤ exp (5*j) := by
  have h : b ≤ exp 5 := by
    have hh : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    rw [show (5:ℝ) = ↑(5:ℕ)*1 by norm_num,Real.exp_natCast_mul]
    exact hb.trans (by convert pow_le_pow_left₀ (by norm_num) hh 5 using 1; norm_num)
  rw [mul_comm,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hb₀ h _

private theorem small_power {n : ℕ} {η : ℝ} (hε : 0 < ε) (hK : 0 < K) (hη : 0 < η)
    (hn : ε*t ≤ (n:ℝ)) :
    (exp (-(30*K+η)/ε))^n ≤ exp (-(30*K+η)*t) := by
  rw [← Real.exp_natCast_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hε]
  linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ 30*K+η by positivity)]

theorem mark_mass_bound_at {η : ℝ} (hη : 0 < η) (ht : 0 < t) (hε : 0 < ε) (hK : 0 < K)
    (ha : a = exp (-(30*K+η)/ε)) (hx : ∀ i < j, x i < x (i+1))
    (hk : markBudget t x j ≤ K*t)
    (hm : ε*t ≤ ((P.card + (markTiny t a x j).card:ℕ):ℝ)) :
    t^3 * 10^j * a^P.card * (∏ i ∈ range j,
      ((1+markWidth t x i)^6 * markMass t (markWidth t x i))) ≤
      t^3 * exp (-12*K*t-η*t) * ∏ i ∈ range j, markBoost t a (markWidth t x i) := by
  have ha' : 0 < a := ha.symm ▸ exp_pos _
  let S := ∑ i ∈ range j, log (1+markWidth t x i)
  let M := ∏ i ∈ range j, markBoost t a (markWidth t x i)
  have hM : 0 ≤ M := prod_nonneg fun i hi =>
    (markBoost_pos ht ha' (markWidth_pos ht (hx i (mem_range.mp hi)))).le
  change (j:ℝ) + S ≤ K*t at hk
  have hjk : (j:ℝ) ≤ K*t := (markBudget_ge ht hx).trans hk
  have he : a^(P.card+(markTiny t a x j).card) ≤ exp (-(30*K+η)*t) := by
    conv_lhs => lhs; rw [ha]
    exact small_power hε hK hη hm
  rw [mass_product ht ha' hx]
  calc
    _ = t^3 * (10^j * exp (6*S) * a^(P.card+(markTiny t a x j).card)) * M := by
      rw [pow_add]; unfold S M; ring
    _ ≤ t^3 * (exp (5*j) * exp (6*S) * exp (-(30*K+η)*t)) * M := by
      have hh := mark_pow (b:=10) (by norm_num) (by norm_num) j
      gcongr
    _ ≤ _ := by
      rw [← exp_add,← exp_add]
      apply mul_le_mul_of_nonneg_right _ hM
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      linarith only [hk,hjk,mul_pos hK ht,Nat.cast_nonneg (α:=ℝ) j]

theorem mark_mass_bound (ht : 0 < t) (hε : 0 < ε) (hK : 0 < K)
    (ha : a = markCut K ε) (hx : ∀ i < j, x i < x (i+1))
    (hk : markBudget t x j ≤ K*t)
    (hm : ε*t ≤ ((P.card + (markTiny t a x j).card:ℕ):ℝ)) :
    t^3 * 10^j * a^P.card * (∏ i ∈ range j,
      ((1+markWidth t x i)^6 * markMass t (markWidth t x i))) ≤
      t^3 * exp (-12*K*t-t) * ∏ i ∈ range j, markBoost t a (markWidth t x i) := by
  simpa only [one_mul] using mark_mass_bound_at (P:=P) one_pos ht hε hK ha hx hk hm

theorem mark_cost_centered (c : ℕ → ℝ) (ht : 0 < t) (hε : 0 < ε) (hK : 0 < K)
    (ha : a = markCut K ε) (hj : 1 ≤ j) (hx : ∀ i < j, x i < x (i+1))
    (hp : P ⊆ range (j-1)) (hk : markBudget t x j ≤ K*t)
    (hm : ε*t ≤ ((P.card + (markTiny t a x j).card:ℕ):ℝ)) :
    lineLaw.real {p | ∀ i < j-1,
      |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2)) - c i| ≤ markBound t a P x i} ≤
      t^3 * exp (-12*K*t-t) * ∏ i ∈ range j, markBoost t a (markWidth t x i) := by
  have ha' : 0 < a := ha.symm ▸ exp_pos _
  have hs (i : ℕ) (hi : i < j-1) : 0 ≤ markBound t a P x i :=
    (markBound_pos ht ha' (hx i (by omega)) (hx (i+1) (by omega))).le
  refine (stable_slope_centered c hj hx hs).trans ((markBound_prod ht ha' hj hx hp).trans ?_)
  exact mark_mass_bound ht hε hK ha hx hk hm

theorem mark_cost (ht : 0 < t) (hε : 0 < ε) (hK : 0 < K)
    (ha : a = markCut K ε) (hj : 1 ≤ j) (hx : ∀ i < j, x i < x (i+1))
    (hp : P ⊆ range (j-1)) (hk : markBudget t x j ≤ K*t)
    (hm : ε*t ≤ ((P.card + (markTiny t a x j).card:ℕ):ℝ)) :
    lineLaw.real {p | ∀ i < j-1,
      |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| ≤ markBound t a P x i} ≤
      t^3 * exp (-12*K*t-t) * ∏ i ∈ range j, markBoost t a (markWidth t x i) := by
  simpa only [sub_zero] using mark_cost_centered (fun _ => 0) ht hε hK ha hj hx hp hk hm

end OracleCount.GridCone
