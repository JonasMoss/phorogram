module

public import EdgePlaces.RunsEnd
public import PseudoRegular.StageH
import Mathlib.Tactic

/-! # Many bins and many runs: `ends_limit` with p = 5

The limit loss with ν n^(1/3) bins is `budgetG f ν`, and with ν n^(1/3) runs `capG f ν`. Each is the
least value of ∫ θ f ψ(ν ρ/θ), with ψ = `conj P` for the price P of a bin or a run
(`bins_leastLoss`, `runs_leastLoss`). So both ends are `ends_limit`: `bins_end` and `runs_end`. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open GeneralPilot SharpRisk GridGeneral ScoreWeight Budget PseudoRegular
variable {f : ℝ → ℝ}

theorem bins_curve : EndLaw (conj priceP) sharpC (5^5/6^6 * cP^6) 5 := PriceLaw.curve cP_law

theorem runs_curve : EndLaw (conj priceU) sharpC (5^5/6^6 * cU^6) 5 := RunLaw.curve cU_law

/-- **Many bins.** -/
theorem bins_end (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    (edgeInt f 5 ≠ ⊤ → Tendsto (fun ν : ℝ => ν^5 * (budgetG f ν - Tolerance.oracleC f)) atTop
      (𝓝 (5^5/6^6 * cP^6 * (edgeInt f 5).toReal^6))) ∧
    (edgeInt f 5 = ⊤ →
      Tendsto (fun ν : ℝ => ν^5 * (budgetG f ν - Tolerance.oracleC f)) atTop atTop) :=
  bins_law_end cP_law h hne

/-- **Many runs.** -/
theorem runs_end (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    (edgeInt f 5 ≠ ⊤ → Tendsto (fun ν : ℝ => ν^5 * (capG f ν - Tolerance.oracleC f)) atTop
      (𝓝 (5^5/6^6 * cU^6 * (edgeInt f 5).toReal^6))) ∧
    (edgeInt f 5 = ⊤ →
      Tendsto (fun ν : ℝ => ν^5 * (capG f ν - Tolerance.oracleC f)) atTop atTop) :=
  runs_law_end cU_law h hne

end OracleCount.EdgePlaces
