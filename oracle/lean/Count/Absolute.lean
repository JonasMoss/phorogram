module

public import Count.Energy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Curves with square-integrable derivative and absolute continuity have
the disjoint-increment budget used in the simultaneous estimates. -/

open MeasureTheory Set
@[expose] public section
namespace OracleCount

/-- An explicit integrability assumption prevents a divergent squared
derivative from being assigned energy zero by the total integral. -/
theorem HasEnergyOn.of_absolute {u : ℝ → ℝ} {l r E : ℝ} (hlr : l ≤ r)
    (hu : AbsolutelyContinuousOnInterval u l r)
    (hi : IntervalIntegrable (fun x => deriv u x ^ 2) volume l r)
    (hE : (∫ x in l..r, deriv u x ^ 2) ≤ E) : HasEnergyOn u l r E := by
  constructor
  · exact (intervalIntegral.integral_nonneg_of_forall hlr (fun x => sq_nonneg (deriv u x))).trans hE
  intro ι _ s t h
  refine le_trans ?_ ((h.sum_integral_le hlr hi (fun _ => sq_nonneg _)).trans hE)
  refine Finset.sum_le_sum fun i _ => ?_
  have hac : AbsolutelyContinuousOnInterval u (s i) (t i) := by
    apply hu.mono
    rw [uIcc_of_le (h.lt i).le, uIcc_of_le hlr]
    exact Icc_subset_Icc (h.left i) (h.right i)
  have hs := integral_cauchy (h.lt i) hac.intervalIntegrable_deriv
    (restrict_interval hi (h.left i) (h.lt i).le (h.right i))
  rw [hac.integral_deriv_eq_sub, mul_comm] at hs
  exact (div_le_iff₀ (sub_pos.mpr (h.lt i))).mpr hs

end OracleCount
