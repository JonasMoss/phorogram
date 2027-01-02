module

public import TameBins.Defs
public import BorelCounts.Renewal
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The theorems on densities with finitely many pieces, as statements

Nothing is proved here. All of these goals are proved, see `oracle/COUNT-LEAN.md`. `D` is any closed
interval that contains the support: a bounded interval, a half-line or the line.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins

/-- With a probability that tends to one there is a best histogram, and all of them have the
property `A`. -/
def Likely (f : ℝ → ℝ) (D : Set ℝ) (A : ℕ → List ℕ → Prop) : Prop :=
  Tendsto (fun n : ℕ => (samples f n).real
    {X | ¬((best f D X).Nonempty ∧ ∀ c ∈ best f D X, A n c)}) atTop (𝓝 0)

/-- **The number and the contents of the bins, finite case.** If `∫ (f |f'|)^(1/3)` is finite, the
number of bins is about `κ n^(2/3)` times this integral, and the shares of the bins with
`k = 1, 2, …` observations converge to the Borel law. -/
def CountLaw : Prop := ∃ κ : ℝ, 0 < κ ∧ ∀ f D, Shape f → IsDomain f D → (∃ x, deriv f x ≠ 0) →
  Integrable (rate f) → 0 < ∫ x, rate f x ∧
    ∀ ε : ℝ, 0 < ε → Likely f D fun n c =>
      |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - κ * ∫ x, rate f x| ≤ ε ∧
      ∑' k, |share c (k + 1) - OracleCount.borelMass (k + 1)| ≤ ε

/-- The sparse law: `3/2 e^(-1/2)` for `k = 1`, and `e^(-k/2) (k-1)^(k-1) / (2^k k!)` for `k ≥ 2`. -/
def sparse (k : ℕ) : ℝ := if k = 1 then 3 / 2 * Real.exp (-(1 / 2)) else
  Real.exp (-(k / 2)) * ((k : ℝ) - 1) ^ (k - 1) / (2 ^ k * k.factorial)

/-- **The contents of the bins.** There is one family of laws `π p`, `1 ≤ p ≤ ∞`, such that the
shares of the bins with `k = 1, 2, …` observations converge to `π (index f)`, for all best histograms
at once. The family starts with the sparse law, moves continuously, and is the Borel law from
`p = 3/2` on. For `1 < p < 3/2` the last clause determines `π p`, since each such `p` is the index of a
density in the class. Without `LogShape` the statement is false. -/
def ContentsLaw : Prop := ∃ π : ℝ≥0∞ → ℕ → ℝ,
  (∀ p, 1 ≤ p → (∀ k, 0 ≤ π p k) ∧ HasSum (fun k => π p (k + 1)) 1) ∧
  (∀ k, 1 ≤ k → π 1 k = sparse k) ∧
  (∀ p, 3 / 2 ≤ p → ∀ k, 1 ≤ k → π p k = OracleCount.borelMass k) ∧
  (∀ k, 1 ≤ k → ContinuousOn (fun p => π p k) (Ici 1)) ∧
  ∀ f D, Shape f → LogShape f → IsDomain f D → (∃ x, deriv f x ≠ 0) →
    ∀ ε : ℝ, 0 < ε → Likely f D fun _ c => ∑' k, |share c (k + 1) - π (index f) (k + 1)| ≤ ε

/-- The probability of the places so far out that `n t f(t) ≤ 1`. Here `t` is the distance to the
nearest pole, or to 0. -/
def farMass (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (law f).real {x | n * (Metric.infDist x (insert 0 (poles f)) * f x) ≤ 1}

/-- **The heaviest tails and poles**: `ell f` has no finite moment of positive order. Then the number
of bins is about `√e / 2` times the expected number of observations that are far out, and the
contents follow the sparse law. -/
def SparseLaw : Prop := ∀ f D, Shape f → LogShape f → IsDomain f D → index f = 1 →
  ∀ ε : ℝ, 0 < ε → Likely f D fun n c =>
    |(c.length : ℝ) / (n * farMass f n) - √(Real.exp 1) / 2| ≤ ε ∧
    ∑' k, |share c (k + 1) - sparse (k + 1)| ≤ ε

/-- The standard Rayleigh law, with density `x e^(-x²/2)` on `x > 0`. -/
def rayleigh : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (if 0 < x then x * Real.exp (-(x ^ 2 / 2)) else 0)

/-- A normal variable with variance `s`, and `K` standard Rayleigh variables, all independent. -/
def limitLaw (s : ℝ≥0) (K : ℕ) : Measure (ℝ × (Fin K → ℝ)) :=
  (gaussianReal 0 s).prod (Measure.pi fun _ => rayleigh)

/-- A count, centred at its mean and divided by `√n`. -/
def centred (count : ∀ {n : ℕ}, (Fin n → ℝ) → ℕ) (f : ℝ → ℝ) (n : ℕ) (X : Fin n → ℝ) : ℝ :=
  ((count X : ℝ) - ∫ Y, (count Y : ℝ) ∂samples f n) / √n

/-- Convergence in law together with the first two moments: the means of all continuous functions of
at most quadratic growth converge. -/
def ConvergesTo {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (f : ℝ → ℝ)
    (Y : ∀ n : ℕ, (Fin n → ℝ) → E) (ν : Measure E) : Prop :=
  (∀ n, AEMeasurable (Y n) (samples f n)) ∧ ∀ φ : E → ℝ, Continuous φ →
    (∃ C, ∀ z, |φ z| ≤ C * (1 + ‖z‖ ^ 2)) →
      Tendsto (fun n => ∫ X, φ (Y n X) ∂samples f n) atTop (𝓝 (∫ z, φ z ∂ν))

/-- **The normal limit**, with a Rayleigh term for each flat interval in the greatest count. The
number `v` is the same for all densities. -/
def NormalLimit : Prop := ∃ v : ℝ≥0, 0 < v ∧ ∀ f D, Shape f → IsDomain f D →
  ∀ (K : ℕ) (J : Fin K → Set ℝ), Flats f J →
    ConvergesTo f (centred (least f D) f) (gaussianReal 0 (v * (slopeMass f).toNNReal)) ∧
    ConvergesTo f (centred (greatest f D) f)
      ((limitLaw (v * (slopeMass f).toNNReal) K).map fun z =>
        z.1 + ∑ k, √((law f).real (J k)) * (z.2 k - √(Real.pi / 2)))

/-- **The gap.** Jointly with the least count, the difference of the greatest and the least count,
divided by `√n`, converges to a sum of independent Rayleigh variables, one for each flat interval.
The sum is independent of the normal limit of the least count. The number `v` is the one of
`NormalLimit` (`gapLaw_all`). -/
def GapLaw : Prop := ∃ v : ℝ≥0, 0 < v ∧ ∀ f D, Shape f → GapEnds f → IsDomain f D →
  ∀ (K : ℕ) (J : Fin K → Set ℝ), Flats f J →
    ConvergesTo f
      (fun n (X : Fin n → ℝ) =>
        (centred (least f D) f n X, ((greatest f D X : ℝ) - least f D X) / √n))
      ((limitLaw (v * (slopeMass f).toNNReal) K).map fun z =>
        (z.1, ∑ k, √((law f).real (J k)) * z.2 k))

end TameBins
