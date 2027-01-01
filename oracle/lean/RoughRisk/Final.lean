module

public import RoughRisk.Main
public import RoughRisk.Slope.Outside

/-! # One histogram rule for densities rougher than bounded variation: the final statements

`rough_rule`: one rule has the limit C ∫ (f |slope|)^(2/3) for every bounded density with a finite
roughness of some order p > 2/3. p = 1 is bounded variation and p = 2 is H¹, see `roughLE_of_bv` and
`roughLE_of_ac`. `rough_example` is a density outside of bounded variation. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {f : ℝ → ℝ} {M : ℝ}

/-- **The best bins after the data, under condition (A).** -/
theorem bestBins (h : BDens f M) (hA : NoGather f) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 (roughLimit f)) :=
  bestBins_of slopeExists h hA

/-- **One rule for bounded variation and for condition (D).** -/
theorem roughRule : RoughRule := rule_of slopeExists

/-- **One rule for all finite roughnesses of order p > 2/3.** The rule does not know f, p, the
roughness V or the bound M. -/
theorem rough_rule : ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
    (∀ n, CountableRule (B n)) ∧ (∀ n X, FreePartition (B n X)) ∧
    ∀ f M p V, BDens f M → 2/3 < p → RoughLE f p V →
      (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (GeneralPilot.sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, histLoss f X (B n X) ∂GeneralPilot.sampleLaw f n) atTop (𝓝 (roughLimit f)) := by
  obtain ⟨B, h1, h2, _, h3⟩ := roughRule
  exact ⟨B, h1, h2, fun f M p V h hp hV => h3 f M h (hV.graded hp)⟩

/-- Where f has a derivative almost everywhere, the limit is the earlier one. -/
theorem roughLimit_eq (h : BDens f M) (hd : ∀ᵐ x ∂unitVol, DifferentiableAt ℝ f x) :
    roughLimit f = limitRisk f := by
  rw [roughLimit, limitRisk]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact integral_congr_ae (hd.mono fun x hx => by simp only [roughRate, slope_eq_deriv h hx])

/-- **The example.** A bounded density with a finite roughness of every order p < 1 and a positive
limit. No change on a null set gives it bounded variation. -/
theorem rough_example : ∃ f, BDens f 2 ∧ (∀ p, 0 < p → p < 1 → ∃ V, RoughLE f p V) ∧
    (∀ g, g =ᵐ[unitVol] f → ¬ BoundedVariationOn g (Icc 0 1)) ∧ 0 < roughLimit f :=
  ⟨rungs, rungs_dens, fun _ => rungs_rough, fun _ => rungs_not_bv, rungs_limit_pos⟩

end OracleCount.RoughRisk
