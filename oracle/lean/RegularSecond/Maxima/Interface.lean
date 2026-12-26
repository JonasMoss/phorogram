module

public import Mathlib

/-! # Maxima of linear plus quadratic Gaussian forms: definitions and statements

Section 3 of `oracle/notes/regular-ranking.md`. The forms are $X=w^\top Aw-\mathrm{tr}A+b^\top w$
for a standard normal vector $w$, with explicit formulas for variances and covariances. The
statements are uniform in the dimension and in the family. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- The law of a standard normal vector with coordinates indexed by κ. -/
def normalLaw (κ : Type*) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (κ : Type*) [Fintype κ] : IsProbabilityMeasure (normalLaw κ) := by
  unfold normalLaw; infer_instance

variable {κ : Type*} [Fintype κ]

/-- $w^\top Aw-\mathrm{tr}A+b^\top w$. -/
def gForm (A : Matrix κ κ ℝ) (b : κ → ℝ) (w : κ → ℝ) : ℝ :=
  ∑ j, ∑ k, A j k * w j * w k - ∑ j, A j j + ∑ j, b j * w j

/-- The covariance of two forms with symmetric matrices. -/
def gCov (A : Matrix κ κ ℝ) (b : κ → ℝ) (A' : Matrix κ κ ℝ) (b' : κ → ℝ) : ℝ :=
  2 * ∑ j, ∑ k, A j k * A' j k + ∑ j, b j * b' j

/-- The variance of a form with a symmetric matrix. -/
def gVar (A : Matrix κ κ ℝ) (b : κ → ℝ) : ℝ := gCov A b A b

/-- The operator norm of A on ℓ² is at most q. -/
def OpBound (A : Matrix κ κ ℝ) (q : ℝ) : Prop :=
  0 ≤ q ∧ ∀ w : κ → ℝ, ∑ j, (∑ k, A j k * w k) ^ 2 ≤ q ^ 2 * ∑ k, w k ^ 2

/-- $\sqrt{2\log N}$. -/
def gLevel (N : ℝ) : ℝ := √(2 * log N)

/-- **Upper half of Lemma 1**, with variances at most $(1+\delta)\sigma^2$ and an exponential tail
above the level, which also controls moments. -/
def MaximaUpper : Prop := ∀ ε ∈ Ioo (0:ℝ) 1, ∃ δ > (0:ℝ),
  ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (A : ι → Matrix κ κ ℝ) (b : ι → κ → ℝ) (N σ q : ℝ),
    1 ≤ N → (Fintype.card ι : ℝ) ≤ N → 0 < σ → (∀ i, (A i).IsSymm) → (∀ i, OpBound (A i) q) →
    q * gLevel N ≤ δ * σ → (∀ i, gVar (A i) (b i) ≤ (1 + δ) * σ ^ 2) → ∀ z ≥ (0:ℝ),
    (normalLaw κ).real {w | ∃ i, σ * ((1 + ε) * gLevel N + z) ≤ gForm (A i) (b i) w} ≤
      N ^ (-ε) * exp (-(z * gLevel N))

/-- **Lower half of Lemma 1.** Only an upper bound on the covariances is needed. -/
def MaximaLower : Prop := ∀ ε ∈ Ioo (0:ℝ) 1, ∃ δ > (0:ℝ), ∃ N₀ : ℝ,
  ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (A : ι → Matrix κ κ ℝ) (b : ι → κ → ℝ) (q : ℝ),
    N₀ ≤ Fintype.card ι → (∀ i, (A i).IsSymm) → (∀ i, OpBound (A i) q) →
    q * gLevel (Fintype.card ι) ≤ δ → (∀ i, |gVar (A i) (b i) - 1| ≤ δ) →
    (∀ i j, i ≠ j → gCov (A i) (b i) (A j) (b j) ≤ δ) →
    (normalLaw κ).real {w | ∀ i, gForm (A i) (b i) w < (1 - ε) * gLevel (Fintype.card ι)} ≤ ε

end OracleCount.RegularSecond
