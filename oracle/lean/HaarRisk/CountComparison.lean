module
public import HaarRisk.GaussianLimit
public import HaarRisk.BridgeShift
import Mathlib.Tactic

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

variable {f P : ℝ → ℝ} {S : Finset ℝ} {hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1}
open Information ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ}

/-- Expected scaled ISE, using the actual sample and unrestricted finite trees. -/
def empiricalRisk (S : Finset ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∫ X, dictLoss f X (fractionCuts S) 0 ∂sampleLaw f n

/-- A comparison on a common space. The discrepancy is in raw count units,
and Z supplies the rank-one bridge correction. -/
structure CountComparison (μ : Measure Ω) (f : ℝ → ℝ) (n : ℕ) (r : ℝ)
    (X : Ω → Fin n → ℝ) (Y : Ω → ℝ → ℝ) (D Z : Ω → ℝ) : Prop where
  sample : MeasurePreserving X μ (sampleLaw f n)
  noise : MeasurePreserving Y μ (whiteLaw.map (fun ω t =>
    whiteProcess (densityAmp f) (widthScale n) t ω))
  diff : ∀ᵐ ω ∂μ, ∀ x ∈ Icc (0:ℝ) 1,
    |widthScale n * (leftCDF (X ω) x - prim (ext f) x) -
      (Y ω x - Z ω / √(widthScale n) * prim (ext f) x)| ≤ widthScale n / n * D ω
  error : Integrable (fun ω => (widthScale n * widthScale n / n * D ω)^2) μ
  bound : (∫ ω, (widthScale n * widthScale n / n * D ω)^2 ∂μ) ≤ r
  normal : Integrable (fun ω => Z ω ^ 2) μ
  second : (∫ ω, Z ω ^ 2 ∂μ) = 1

end OracleCount.HaarRisk
