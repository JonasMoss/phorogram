module

public import RegularSecond.GoalsUnit
public import GeneralPilot.Hats

/-! # The target statements for all of H¹[0,1]

One formula for the value of hindsight, `oracle/notes/regular-formula.md`, and a spline rule that
finds the hindsight choice, `oracle/notes/regular-exact.md`. These are definitions and nothing is
claimed. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- The least loss of any number of bins. -/
def leastLoss {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := ⨅ m : {m : ℕ // 0 < m}, lossAt f m X

/-- $N_n(t)$, the number of m whose risk is within $t\gamma_n$ of the least risk. -/
def levelCount (f f' : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  Nat.card {m : ℕ // 0 < m ∧ riskAt f n m ≤ unitRisk f n + t * unitScale f f' n}

/-- $\Phi_n=\sup_{t\ge0}\big[\sqrt{\tfrac43\log N_n(t)/\log m_0}-t\big]$. -/
def formulaValue (f f' : ℝ → ℝ) (n : ℕ) : ℝ :=
  ⨆ t : {t : ℝ // 0 ≤ t}, (√(4 / 3 * (log (levelCount f f' n t) / log (bestCount f' n))) - t)

/-- **Goal 3.** The formula, for every nonuniform density in H¹[0,1]: in mean, and hence for the
expected gain. The first two parts say that the integrals and the supremum mean what they should. -/
def FormulaUnit : Prop := ∀ f f' : ℝ → ℝ, UnitH1 f f' →
  (∀ n, 0 < n → Integrable (leastLoss (n := n) f) (sampleLaw f n)) ∧
  (∀ᶠ n in atTop, BddAbove (range fun t : {t : ℝ // 0 ≤ t} =>
    √(4 / 3 * (log (levelCount f f' n t) / log (bestCount f' n))) - t)) ∧
  Tendsto (fun n : ℕ => ∫ X, |(unitRisk f n - leastLoss f X) / unitScale f f' n
    - formulaValue f f' n| ∂sampleLaw f n) atTop (𝓝 0) ∧
  Tendsto (fun n => unitGain f n / unitScale f f' n - formulaValue f f' n) atTop (𝓝 0)

/-- **Goal 4.** For every nonuniform density in H¹[0,1] the gain is at most $2/\sqrt3$ in the limit,
and for one of them the limit points are exactly $[0,2/\sqrt3]$. -/
def LimitPointsUnit : Prop :=
  (∀ f f' : ℝ → ℝ, UnitH1 f f' → ∀ c, MapClusterPt c atTop
    (fun n => unitGain f n / unitScale f f' n) → c ∈ Icc 0 (2 / √3)) ∧
  ∃ f f' : ℝ → ℝ, UnitH1 f f' ∧ (∀ x ∈ Icc (0:ℝ) 1, 1 / 2 ≤ f x) ∧
    ∀ c ∈ Icc 0 (2 / √3), MapClusterPt c atTop fun n => unitGain f n / unitScale f f' n

/-- **Goal 5.** Best and second best loss differ by more than $\varepsilon\sqrt{m_0}/(n\sqrt{\log n})$
except with probability at most Cε. -/
def GapUnit : Prop := ∀ f f' : ℝ → ℝ, UnitH1 f f' → ∃ C : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
  sampleLaw f n {X | ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ m ≠ k ∧ (∀ j, 0 < j → lossAt f m X ≤ lossAt f j X) ∧
    lossAt f k X ≤ lossAt f m X + ε * (√(bestCount f' n) / (n * √(log n)))} ≤ ENNReal.ofReal (C * ε)

/-- The least squares continuous linear spline with J equal cells. -/
def splinePilot {n : ℕ} (J : ℕ) (X : Fin n → ℝ) : ℝ → ℝ :=
  GeneralPilot.linPilot (GeneralPilot.hatKernel J) X

/-- Squared distance of the histogram with m equal bins to the spline. -/
def splineCrit {n : ℕ} (J m : ℕ) (X : Fin n → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (hist (1 / m) 0 X x - splinePilot J X x) ^ 2

/-- **Goal 6.** Under (S), with $\lceil cn^{1/4}\rceil$ cells, the number of bins that brings the
histogram closest to the spline is, with probability tending to 1, the one with the least loss of
all, and both minimizers are unique. -/
def ExactChoiceUnit : Prop := ∀ (f f' : ℝ → ℝ) (c : ℝ), UnitDensity f f' → 0 < c →
  Tendsto (fun n : ℕ => sampleLaw f n {X | ¬ ∃ m ∈ menu n, 0 < m ∧
    (∀ k ∈ menu n, k ≠ m → splineCrit ⌈c * (n:ℝ) ^ (1/4 : ℝ)⌉₊ m X <
      splineCrit ⌈c * (n:ℝ) ^ (1/4 : ℝ)⌉₊ k X) ∧
    ∀ k, 0 < k → k ≠ m → lossAt f m X < lossAt f k X}) atTop (𝓝 0)

end OracleCount.RegularSecond
