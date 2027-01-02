module
public import GridCounts.StableRampBudget
import Mathlib.Tactic

/-! # Tilt sizes on the successive grids

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At each subdivision divide the height threshold by two and double the tilt. The measured cost of the test then falls by at least a factor of two.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {γ h H d K : ℝ}

theorem ramp_subgrid (hd : 0 < d) (hd' : d ≤ 1) (n a : ℕ) :
    0 < d/256^a ∧ d/256^a ≤ 1 ∧ ((n*256^a:ℕ):ℝ)*(d/256^a) = n*d := by
  refine ⟨by positivity,(div_le_self hd.le (one_le_pow₀ (by norm_num))).trans hd',?_⟩
  push_cast
  field_simp

theorem ramp_subgrid_cost (hd : 0 < d) (he : 3*γ + 2*h^2*d ≤ 2*h*H) (a : ℕ) :
    3*γ + 2*(h*2^a)^2*(d/256^a) ≤ 2*(h*2^a)*(H/2^a) := by
  rw [show 2*(h*2^a)*(H/2^a) = 2*h*H by field_simp,
    show 2*(h*2^a)^2*(d/256^a) = 2*h^2*d*((2^a)^2/256^a) by ring]
  refine le_trans (add_le_add (le_refl _) (mul_le_of_le_one_right (by positivity) ?_)) he
  rw [div_le_one (by positivity),pow_right_comm]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem ramp_subgrid_mean (hK : 0 < K) (hh : 0 ≤ h) (hd : 0 < d) (a : ℕ) :
    K*(1+h*2^a)*(h*2^a)^2*√(d/256^a) ≤ K*(1+h)*h^2*√d/2^a := by
  have hc : 1+h*2^a ≤ (1+h)*2^a := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ (by norm_num)) le_rfl
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hK.le) (sq_nonneg _))
    (sqrt_nonneg _)).trans_eq ?_
  have he : (256:ℝ)^a = ((2^a)^4:ℝ)^2 := by
    rw [pow_right_comm (2:ℝ) a 4,pow_right_comm ((2:ℝ)^4) a 2]
    norm_num
  rw [he,sqrt_div hd.le,sqrt_sq (by positivity)]
  field_simp

end OracleCount.GridCone
