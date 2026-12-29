module
public import GridCounts.LocalShiftGaussian
import Mathlib.Tactic

/-! # Derivative of a Gaussian image

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The central image
gives the local score after scaling and multiplication by the cutoff.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def imageSlope (b z : ℝ) : ℝ := -(z/b^2) * gaussKernel b z

theorem imageSlope_score {b : ℝ} (hb : 0 < b) (χ : ℝ → ℝ) (x t : ℝ) :
    χ t * imageSlope b (x-t) = localGaussianScore χ b x t / b^2 := by
  rw [localGaussianScore_eq, imageSlope, gaussKernel, gaussKernel, div_one]
  field_simp

theorem imageSlope_deriv (b x z : ℝ) :
    HasDerivAt (fun u => gaussKernel b (u-z)) (imageSlope b (x-z)) x := by
  have h := ((hasDerivAt_id' x).sub_const z).div_const b
  have hd := ((((h.pow 2).neg.div_const 2).exp).div_const (b * √(2 * Real.pi)))
  exact hd.congr_deriv (by simp only [Pi.neg_apply,Pi.pow_apply,imageSlope,gaussKernel]; ring)

end OracleCount.GridCone
