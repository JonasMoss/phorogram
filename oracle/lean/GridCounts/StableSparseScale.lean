module
public import GridCounts.StableSparsePool
import Mathlib.Tactic

/-! # Rates for two successive selections of knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A polynomial factor can be absorbed by one dyadic step. Even after enlarging the height band for the shifts, a batch of size 2^(58d) suffices.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem sparse_cost_step {K J P : ℝ} (hK : 0 < K) (hJ : 0 < J) (hP : 0 < P) (n : ℕ) :
    ∀ᶠ d : ℕ in atTop, 32*P*sparseCost K J (n*d) ≤ 2^d := by
  let C := 32*P*((2+2*(n:ℝ))*J+K)
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).eventually
      (ge_mem_nhds (one_div_pos.mpr hC))] with d hd he
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h : (d:ℝ) ≤ 1/C*2^d := by simpa using (div_le_iff₀ (by positivity : (0:ℝ) < 2^d)).mp he
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hC] at h
  refine le_trans ?_ h
  unfold C sparseCost
  push_cast
  linarith only [mul_nonneg (by positivity : 0 ≤ 32*P*(2*J+K)) (sub_nonneg.mpr hd')]

theorem sparse_batch_scale {C : ℝ} (hC : 0 < C) :
    ∀ᶠ d : ℕ in atTop,
      (exp 3-1)*(32*((1+3*(2:ℝ)^(70*d))*2^(73*d))*√(C/2^(172*d))) ≤ 2^(58*d) := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
    ((exp 3-1)*(32*4*√C))] with d hd
  have he := sub_nonneg.mpr (one_le_exp (by norm_num : (0:ℝ) ≤ 3))
  have hb : 1 ≤ (2:ℝ)^(70*d) := one_le_pow₀ (by norm_num)
  rw [sqrt_div hC.le,show (2:ℝ)^(172*d) = (2^(86*d))^2 by rw [← pow_mul]; congr 1; omega,
    sqrt_sq (by positivity)]
  calc
    _ ≤ (exp 3-1)*(32*((4*(2:ℝ)^(70*d))*2^(73*d))*(√C/2^(86*d))) := by
      gcongr
      linarith only [hb]
    _ = (exp 3-1)*(32*4*√C)*2^(57*d) := by
      field_simp
      rw [mul_assoc,mul_assoc (exp 3-1) _ (2^(57*d)),← pow_add,← pow_add,show 70*d+73*d=86*d+57*d by omega]
    _ ≤ 2^d*2^(57*d) := by gcongr
    _ = _ := by rw [← pow_add]; congr 1; omega

end OracleCount.GridCone
