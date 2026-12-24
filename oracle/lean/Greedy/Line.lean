import Greedy.Affine
import H1Counts.Public

/-! # Eligibility of the affine model for the sharp risk theorems -/

open MeasureTheory OracleCount
namespace GreedyAffine

theorem density {b : ℝ} (h0 : 0 ≤ b) (h2 : b ≤ 2) : H1Density (line b) := by
  have h := (h1_iff (f := line b)).mpr
    ⟨fun _ => b,intervalIntegrable_const,intervalIntegrable_const,by
      intro x _
      simp [line,intervalIntegral.integral_const]
      ring⟩
  refine ⟨h.1,h.2,?_,line_mass _⟩
  intro x hx
  unfold line
  nlinarith [mul_nonneg h0 hx.1]

theorem deriv_line (b x : ℝ) : deriv (line b) x = b := by
  have h := ((((hasDerivAt_id' x).sub_const (1/2 : ℝ)).const_mul b).const_add 1).deriv
  change deriv (fun y => 1 + b * (y - 1/2)) x = b
  simpa only [mul_one] using h

end GreedyAffine
