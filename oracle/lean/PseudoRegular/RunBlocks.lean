module

public import PseudoRegular.RunAverage
public import PseudoRegular.RunDens
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {T k : ℕ} {f g : ℝ → ℝ} {t : ℝ}

/-- The scaled sum of the block values converges. -/
theorem blockSumU_tendsto (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n), ∫ X, blockU t f X (blocks T n) (T*k) J
      ∂iidLaw (densLaw f) n) / (n:ℝ)^(1/3:ℝ)) atTop
        (𝓝 ((∫ x in (0:ℝ)..1, runRisk t |g x| (f x) (1/k) (T*k)) / T)) := by
  have h := (blocks_ratio T).mul (averageU_limit ht hD hT hk)
  rw [one_div_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  field_simp

end OracleCount.PseudoRegular
