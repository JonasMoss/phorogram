module

public import Uniform.Compact
public import Uniform.Holder
public import SplineSure.Rule

/-! # One rule with all properties

The uniform statements hold for every rule that is fitted to the cross-validated spline. So the rule
of `data_driven_ae` has them too. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Uniform
open GeneralPilot SharpRisk SharpCount AlmostSure

/-- **One rule for everything, uniformly.** One histogram computed from the sample alone, fitted to
a linear spline chosen by cross-validation, has all of the following properties.
* Compact sets: if S is a set of densities that is compact in H¹[0,1] and does not contain the
  uniform density, the ratio of its risk to the oracle risk tends to one uniformly over S.
* Smooth densities: for α, η > 0 and every L the ratio tends to one uniformly over all densities
  with |f'| ≤ L and |f' x - f' y| ≤ L|x-y|^α on [0,1] that have a value of at least 1+η.
* For every density in H¹[0,1] and along almost every sequence of observations it has the loss and
  the number of occupied bins of the oracle to first order and, if the density is not uniform, the
  Borel law for the contents of the bins. -/
theorem uniform_rule : ∃ s B, FittedRule s B ∧
    (∀ S : Set (ℝ → ℝ), (∀ f ∈ S, H1Density f) → CompactH1 S →
      (∀ f ∈ S, ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ f ∈ S, SharpWithin ε f n (B n)) ∧
    (∀ α L η : ℝ, 0 < α → 0 < η → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ f f' : ℝ → ℝ, HolderDensity α L f f' →
        (∃ x ∈ Icc (0:ℝ) 1, 1 + η ≤ f x) → SharpWithin ε f n (B n)) ∧
    ∀ f : ℝ → ℝ, H1Density f → ∀ᵐ ω ∂seqLaw f,
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * histLoss f (first n ω) (B n (first n ω))) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
      Tendsto (fun n : ℕ => (occupied (first n ω) (B n (first n ω)) : ℝ) / (n:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ))) ∧
      ((∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → Tendsto (fun n => ∑' k : ℕ,
        |(sizeCount (first n ω) (B n (first n ω)) (k+1) : ℝ) /
          occupied (first n ω) (B n (first n ω)) - borelMass (k+1)|) atTop (𝓝 0)) := by
  obtain ⟨s, B, hR, H⟩ := SplineSure.data_driven_ae
  exact ⟨s, B, hR, fun S hS hK hne ε hε => uniform_compact hR hS hK hne hε,
    fun α L η hα hη ε hε => uniform_holder hR hα L hη hε, H⟩

end OracleCount.Uniform
