module
public import Penalised.FastSurvivalPair
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! A summable upper bound for each row of pair probabilities, including the diagonal and adjacent sites. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalKernel
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalPair
open scoped Classical

variable (P : Barrier) {x y : ℝ} {d : ℕ}

def weight (d : ℕ) := P.K^4 / P.n * (1/P.n + 4/((d:ℝ)+1))

theorem nonneg (d : ℕ) : 0 ≤ weight P d := by unfold weight; positivity

theorem near (hd : d < 2) : P.K^2 / P.n ≤ weight P d := by
  have he : (d:ℝ) < 2 := by exact_mod_cast hd
  apply le_trans (b := P.K^4 / P.n)
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ P.one (by decide)) (by positivity)
  apply le_mul_of_one_le_right (by positivity)
  exact (show 1 ≤ (4:ℝ)/(d+1) from (le_div_iff₀ (by positivity)).mpr (by linarith)).trans
    (le_add_of_nonneg_left (by positivity))

theorem far (hd : 2 ≤ d) :
    P.K^4 / (P.n * (min P.n (d/2) : ℕ) : ℝ) ≤ weight P d := by
  rw [weight,← div_div,div_eq_mul_one_div (P.K^4 / P.n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total P.n (d/2) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h]
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  have he : 0 < d / 2 := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (show d+1 ≤ 4*(d/2) by omega)

theorem distance (hx : P.n*P.h ≤ x) (hd : x + d*P.h ≤ y) :
    wiener.real (P.node x ∩ P.node y) ≤ weight P d := by
  by_cases h : d < 2
  · exact (measureReal_mono inter_subset_left).trans ((P.single hx).trans (near P h))
  let r := min P.n (d/2)
  have hr : 0 < r := lt_min P.steps (by omega)
  have h2 : 2*(r:ℝ) ≤ d := by exact_mod_cast (show 2*r ≤ d by unfold r; omega)
  have hs : x + r*P.h ≤ y - r*P.h := by
    linarith only [hd,mul_le_mul_of_nonneg_right h2 P.mesh.le]
  exact (P.pair hx hr (min_le_left ..) hs).trans (far P (le_of_not_gt h))

theorem row (N : ℕ) :
    (∑ d ∈ Finset.range N, weight P d) ≤ P.K^4/P.n * (N/P.n + 4*(1+log N)) := by
  simp only [weight, ← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  simp_rw [div_eq_mul_inv,← Finset.mul_sum]
  have ha := harmonic_le_one_add_log N
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  push_cast at ha
  exact mul_le_mul_of_nonneg_left ha (by norm_num)

end OracleCount.Penalised.Extreme.Fast.SurvivalKernel
