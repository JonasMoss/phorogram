module
public import GridCounts.StableRampLawGrid
public import GridCounts.StableRampTV
import Mathlib.Tactic

/-! # Gaussian change of law for a ramp

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A bounded observation of the lattice path can change in expectation
by at most a constant times its bound, the absolute tilt and the square
root of the interval length. The constant is uniform over the mesh.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem rampTilt_integral {u a b M h : ℝ} {k : ℕ} {f : (ℝ → ℝ) → ℝ}
    (hu : 0 < u) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ u*k) (hM : 0 ≤ M)
    (hf : Measurable f) (hf' : ∀ W, |f W| ≤ M)
    (he : ∀ W V : ℝ → ℝ, ∀ c : ℝ,
      (∀ z ∈ latticeSites 0 u ∩ Icc 0 (u*k), V z = W z + c) → f V = f W) :
    |(∫ p, f (rampTilt (linePath p) a b h) ∂lineLaw) - ∫ p, f (linePath p) ∂lineLaw| ≤
      4 * M * |h| * √(b-a) := by
  let g (v : Fin k → ℝ) := f (readGrid (1/u) (gridPath v))
  have hg : Measurable g := by
    apply hf.comp
    apply measurable_pi_iff.mpr
    intro z
    unfold readGrid
    fun_prop
  have hz : rampSteps k u a b 0 = 0 := funext fun i => zero_mul _
  have h₀ : (∫ p, f (linePath p) ∂lineLaw) =
      ∫ v, g v ∂normalProduct 0 (fun _ : Fin k => u.toNNReal) := by
    have heq (W : ℝ → ℝ) : rampTilt W a b 0 = W := by ext z; simp [rampTilt]
    simpa only [heq,hz,add_zero,g] using rampSteps_integral hu ha hab hf he 0
  rw [rampSteps_integral hu ha hab hf he,h₀]
  refine (normalProduct_shift_integral (v:=fun _ => u.toNNReal) (rampSteps k u a b h)
    (fun _ => Real.toNNReal_pos.mpr hu) hM hg (fun _ => hf' _)).trans ?_
  rw [mul_assoc (4*M),← Real.sqrt_sq_eq_abs h,← Real.sqrt_mul (sq_nonneg h)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (rampSteps_cost hu ha hab hb h))
    (by positivity)

end OracleCount.GridCone
