import Survey.Oracle
import TameRisk.Final

/-! # Tame densities

For a density that is definable in an o-minimal structure on the reals the limit of the best bins needs no condition on
the roughness of f. It also holds if J(f) is infinite. Then the mean loss times n^(2/3) tends to infinity. -/

open MeasureTheory Set Filter FirstOrder OracleCount OracleCount.TameRisk
open scoped Topology
noncomputable section
namespace Survey

/-- The integral J is finite. -/
def FiniteJ (f : ℝ → ℝ) : Prop := IntegrableOn (fun x => (f x * |deriv f x|)^(2/3:ℝ)) (Ioc 0 1)

/-- The best bins after the data and the best bins before the data have the limits C J and (3/4)^(2/3) J. -/
def BestBins (f : ℝ → ℝ) : Prop :=
  (FiniteJ f →
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracle f X ∂samples f n) atTop (𝓝 (C * J f)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedRisk f n) atTop (𝓝 ((3/4)^(2/3:ℝ) * J f))) ∧
  (¬ FiniteJ f →
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracle f X ∂samples f n) atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedRisk f n) atTop atTop)

/-- **Tame densities.** Let f be a density on [0,1] with ∫f² finite, definable in an o-minimal structure on the reals.
Then the best bins have their limits, with no condition on f, also if J is infinite. -/
theorem tame.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] (hL : TameBins.OMinimal L) {f : ℝ → ℝ}
    (hf : TameBins.DefinableFun L f) (h0 : ∀ x, 0 ≤ f x) (h2 : MemLp f 2 (volume.restrict (Ioc 0 1)))
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) : BestBins f := by
  simp only [BestBins, oracle_eq, samples_eq, fixedRisk_eq]
  exact tame_limit L hL f hf h0 h2 h1

/-- The density (1-a) x^(-a) on (0,1], and 0 elsewhere. -/
abbrev pole (a : ℝ) : ℝ → ℝ := Shape.pow a

/-- **Poles.** For 0 < a < 1/2 the density (1-a) x^(-a) has these limits, and J is finite exactly if a < 1/4. -/
theorem poles {a : ℝ} (h0 : 0 < a) (h1 : a < 1/2) : BestBins (pole a) ∧ (FiniteJ (pole a) ↔ a < 1/4) ∧
    (a < 1/4 → J (pole a) = (a * (1-a)^2)^(2/3:ℝ) * (3/(1-4*a))) := by
  refine ⟨?_, Shape.pow_finite h0 (by linarith), fun h => Shape.pow_J h0 h⟩
  simp only [BestBins, oracle_eq, samples_eq, fixedRisk_eq]
  exact limits_of_pieces piecesCheap lowerInfinite squareFixed (Shape.pow_dens h1) (Shape.pow_pieces h0)

end Survey
