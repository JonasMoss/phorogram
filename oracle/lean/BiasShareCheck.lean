import BiasShare.Main
import EdgePlaces.Short
import Mathlib.Tactic

/-! Audit of the shares of bias and noise in the loss of a sample. Run with
`lake env lean oracle/lean/BiasShareCheck.lean`. The example uses the density 1/2 + x. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.BiasShare OracleCount.GeneralPilot OracleCount.SharpRisk
open OracleCount.FewKnots
open scoped Topology
noncomputable section

#print axioms loss_split
#print axioms compare_weighted
#print axioms tilted_lower
#print axioms loss_shares
#print axioms near_shares
#print axioms BiasShare.exists_near

/-- Every density in H¹[0,1] has nearly best histograms to which the theorem applies. -/
theorem shares_exist {f : ℝ → ℝ} (h : H1Density f) : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
    (∀ n X, PilotNear f X (B n X) (1/((n:ℝ)+1))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, biasOf f (B n X) ∂sampleLaw f n) atTop
      (𝓝 ((sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))/3)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, noiseOf f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (2*(sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))/3)) := by
  obtain ⟨B, h1, h2, h3⟩ := exists_near h
  exact ⟨B, h2, near_shares h h1 h3 fun n => Eventually.of_forall (h2 n)⟩

/-- For 1/2 + x the limit of the mean bias is positive: C/3 times the integral of (1/2 + x)^{2/3}. -/
example : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, biasOf density (B n X) ∂sampleLaw density n) atTop
      (𝓝 ((sharpC * ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ))/3)) ∧
    0 < (sharpC * ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ))/3 := by
  obtain ⟨B, _, h, _⟩ := shares_exist density_h1
  have hd (y : ℝ) : deriv density y = 1 := by
    have : HasDerivAt density 1 y := by
      unfold density; simpa using (hasDerivAt_id y).const_add (1/2:ℝ)
    exact this.deriv
  have e : ∫ x in (0:ℝ)..1, (density x * |deriv density x|)^(2/3:ℝ) =
      ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hd, abs_one, mul_one, density]
  rw [e] at h
  refine ⟨B, h, ?_⟩
  have h1 : 0 < ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) one_pos
    · exact ((continuous_const.add continuous_id).rpow_const fun _ =>
        Or.inr (by norm_num)).intervalIntegrable _ _
    · have := hx.1; positivity
  have := sharpC_pos
  positivity
