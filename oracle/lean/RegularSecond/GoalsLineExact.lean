module

public import RegularSecond.GoalsUnit
public import RegularSecond.GoalsLine

/-! # The target statements for the exact choice on ℝ and [0,∞)

Near ties are neighbours, and a spline rule finds the hindsight choice on the integer menu,
`oracle/notes/regular-exact-line.md`. These are definitions and nothing is claimed. Probabilities of
sets that need not be measurable are outer measures. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- Distance of two grids: the larger of the difference in 1/h and the difference of the origins in
units of the bin width, mod 1. -/
def gridDist (G G' : ℝ × ℝ) : ℝ :=
  max |1 / G.1 - 1 / G'.1| |G.2 / G.1 - G'.2 / G'.1 - round (G.2 / G.1 - G'.2 / G'.1)|

/-- **Goal 10.** Near ties are neighbours: two grids whose losses are both within
$\eta\sqrt{m_0}/(n\sqrt{\log n})$ of the best are at distance less than ε, except with probability
at most Cη/ε. There is no tail condition. Two grids of the integer menu have distance at least 1. -/
def GapLine : Prop := ∀ Ω ∈ lineDomains, ∀ f f' : ℝ → ℝ, LineH1 Ω f f' → ∀ 𝒢 ∈ lineFamilies Ω,
  ∃ C : ℝ, ∀ η ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Ioc (0:ℝ) (1/2), ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∃ G ∈ 𝒢, ∃ G' ∈ 𝒢, ε ≤ gridDist G G' ∧
      loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + η * (√(lineCount f' n) / (n * √(log n))) ∧
      loss f G'.1 G'.2 X ≤ bestLoss 𝒢 f X + η * (√(lineCount f' n) / (n * √(log n)))}
      ≤ ENNReal.ofReal (C * (η / ε))

/-- A square integrable continuous linear spline on Ω with knots at the multiples of δ. -/
structure LineSpline (Ω : Set ℝ) (δ : ℝ) (s : ℝ → ℝ) : Prop where
  outside : ∀ x ∉ Ω, s x = 0
  sq : MemLp s 2 volume
  linear : ∀ j : ℤ, j * δ ∈ Ω → ∀ x ∈ Icc (j * δ) ((j + 1) * δ),
    s x = s (j * δ) + (x - j * δ) / δ * (s ((j + 1) * δ) - s (j * δ))

/-- The kernel of the projection of L²(Ω) onto these splines. -/
structure SplineKernel (Ω : Set ℝ) (δ : ℝ) (k : ℝ → ℝ → ℝ) : Prop where
  spline : ∀ y ∈ Ω, LineSpline Ω δ fun x => k x y
  reproduces : ∀ s, LineSpline Ω δ s → ∀ y ∈ Ω, ∫ x, k x y * s x = s y

/-- The least squares spline of the sample. -/
def linePilot {n : ℕ} (k : ℝ → ℝ → ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ := (∑ i, k x (X i)) / n

/-- Squared distance of the histogram with bin width 1/m to the spline. -/
def lineCrit {n : ℕ} (k : ℝ → ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∫ x, (hist (1 / m) 0 X x - linePilot k X x) ^ 2

/-- The same up to a constant, but the spline that is averaged over the bin of an observation does
not use that observation: $\|\hat f_m\|^2-\frac2{n^2}\sum_{i\ne j}K_m(X_i,X_j)$, with $K_m(x,y)$ the
average of k(·,y) over the bin of x. -/
def lineCritOut {n : ℕ} (k : ℝ → ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  (∫ x, hist (1 / m) 0 X x ^ 2) - 2 / n ^ 2 * ∑ i, ∑ j ∈ Finset.univ.erase i,
    avg (fun u => k u (X j)) (1 / m) 0 (X i)

/-- The criterion has a unique minimizer over the menu, and it has the least loss of all integers,
also uniquely. -/
def FindsBest {n : ℕ} (f : ℝ → ℝ) (crit : ℕ → (Fin n → ℝ) → ℝ) (X : Fin n → ℝ) : Prop :=
  ∃ m ∈ menu n, 0 < m ∧ (∀ k ∈ menu n, k ≠ m → crit m X < crit k X) ∧
    ∀ k, 0 < k → k ≠ m → lossAt f m X < lossAt f k X

/-- **Goal 11.** Under (S) the spline rule with knot spacing $cn^{-1/4}$ finds the hindsight choice
among the integers 1/h with probability tending to 1. The version that leaves one out needs no tail
condition. The plain version needs f' ∈ L¹ or a log-moment of order 1/2. The spline exists. -/
def ExactChoiceLine : Prop := ∀ Ω ∈ lineDomains, (∀ δ > (0:ℝ), ∃ k, SplineKernel Ω δ k) ∧
  ∀ (f f' : ℝ → ℝ) (c : ℝ) (k : ℕ → ℝ → ℝ → ℝ), LineH1 Ω f f' → HalfSmooth Ω f' → 0 < c →
    (∀ n : ℕ, 0 < n → SplineKernel Ω (c * (n:ℝ) ^ (-(1/4) : ℝ)) (k n)) →
    Tendsto (fun n : ℕ => sampleLaw f n {X | ¬ FindsBest f (lineCritOut (k n)) X}) atTop (𝓝 0) ∧
    (Integrable f' ∨ LogMoment f (1/2) →
      Tendsto (fun n : ℕ => sampleLaw f n {X | ¬ FindsBest f (lineCrit (k n)) X}) atTop (𝓝 0))

end OracleCount.RegularSecond
