module
public import Penalised.FastCountCriterion
public import Penalised.FastInterlace
import Mathlib.Tactic

/-! Score comparison after refreshing the bridges. The probabilistic
inputs are cancellation against the refreshed count and moment
estimates. The slope sandwich uses approximate supports. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LongResponse
open MeasureTheory Filter Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Replace the count in a score correlation by the change upon refresh. -/
theorem refresh_bound {C R S : Ω → ℝ} (hc : MemLp C 2 μ) (hr : MemLp R 2 μ)
    (hs : MemLp S 2 μ) (hz : (∫ x, R x * S x ∂μ) = 0) :
    |∫ x, C x * S x ∂μ| ≤
    √(∫ x, (C x - R x)^2 ∂μ) * √(∫ x, S x ^ 2 ∂μ) := by
  have e : (∫ x, (C x - R x) * S x ∂μ) = ∫ x, C x * S x ∂μ := by
    simp_rw [sub_mul]
    have h₁ : Integrable (fun x => C x * S x) μ := hc.integrable_mul hs
    have h₂ : Integrable (fun x => R x * S x) μ := hr.integrable_mul hs
    rw [integral_sub h₁ h₂, hz, sub_zero]
  rw [← e]
  refine (abs_integral_le_integral_abs).trans ?_
  simp_rw [abs_mul]

  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := fun x => |C x - R x|) (g := fun x => |S x|) Real.HolderConjugate.two_two
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => abs_nonneg _)
    (by simpa using (hc.sub hr).norm) (by simpa using hs.norm)
  simpa only [rpow_two, sq_abs, ← sqrt_eq_rpow] using h

def NearSupport (F : ℝ → ℝ) (t slope err : ℝ) :=
  ∀ u > 0, F u ≤ F t + (u - t) * slope + err


/-- The diameter between two exact supporting slopes is controlled by
the slopes of approximate supports at the two exterior points. -/
theorem bridge_sandwich {F : ℝ → ℝ} {a b c d A B C D ε : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (sa : NearSupport F a A ε) (sb : NearSupport F b B 0)
    (sc : NearSupport F c C 0) (sd : NearSupport F d D ε) :
    0 ≤ B - C ∧ B - C ≤ A - D + ε / (b - a) + ε / (d - c) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  have h₁ : B - A ≤ ε / (b - a) := by
    rw [le_div_iff₀ (sub_pos.mpr hab)]
    linarith [sa b hb, sb a ha]
  have h₂ : D - C ≤ ε / (d - c) := by
    rw [le_div_iff₀ (sub_pos.mpr hcd)]
    linarith [sd c hc, sc d hd]
  constructor
  · apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hbc)
    linarith [sb c hc, sc b hb]
  · linarith

end OracleCount.Penalised.Extreme.Fast.LongResponse
