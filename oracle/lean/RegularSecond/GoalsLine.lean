module

public import RegularSecond.Goals

/-! # The target statements for the formula on ℝ and [0,∞)

The value of hindsight for continuous bin widths, `oracle/notes/regular-formula-line.md`. These are
definitions and nothing is claimed. A density on [0,∞) is extended by 0 and may jump at 0. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- The two unbounded domains, ℝ and [0,∞). -/
def lineDomains : Set (Set ℝ) := {univ, Ici 0}

/-- A density in H¹(Ω) with weak derivative f', both extended by 0. -/
structure LineH1 (Ω : Set ℝ) (f f' : ℝ → ℝ) : Prop where
  outside : ∀ x ∉ Ω, f x = 0 ∧ f' x = 0
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f
  mass : ∫ x, f x = 1
  sq : MemLp f 2 volume
  slope : MemLp f' 2 volume
  ftc : ∀ x ∈ Ω, ∀ y ∈ Ω, f y - f x = ∫ t in x..y, f' t

/-- (S): the L²(Ω) modulus of f' is O(δ^{1/2}). -/
def HalfSmooth (Ω : Set ℝ) (f' : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, ∫ x in Ω, (f' (x + t) - f' x) ^ 2 ≤ C * t

/-- The grids with origin 0 and an integer number of bins per unit length. -/
def integerGrids : Set (ℝ × ℝ) := {G | ∃ m : ℕ, 0 < m ∧ G = (1 / (m:ℝ), 0)}

/-- The families of grids on Ω: any origin on ℝ only, origin 0, or the integer menu. -/
def lineFamilies (Ω : Set ℝ) : Set (Set (ℝ × ℝ)) :=
  {𝒢 | (𝒢 = freeGrids ∧ Ω = univ) ∨ 𝒢 = fixedGrids ∨ 𝒢 = integerGrids}

/-- $m_0=(An/6)^{1/3}$ with $A=\int f'^2$. -/
def lineCount (f' : ℝ → ℝ) (n : ℕ) : ℝ := ((∫ x, f' x ^ 2) * n / 6) ^ (1/3 : ℝ)

/-- $\gamma_n=\|f\|\sqrt{m_0\log m_0}/n$. -/
def lineScale (f f' : ℝ → ℝ) (n : ℕ) : ℝ :=
  √(∫ x, f x ^ 2) * √(lineCount f' n * log (lineCount f' n)) / n

/-- $N_n(t)$: the number of integers m such that some grid with 1/h in [m, m+1) has risk within
$t\gamma_n$ of the least risk in the family. -/
def lineLevel (𝒢 : Set (ℝ × ℝ)) (f f' : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  Nat.card {m : ℕ // ∃ G ∈ 𝒢, (m:ℝ) ≤ 1 / G.1 ∧ 1 / G.1 < m + 1 ∧
    risk f n G.1 G.2 ≤ bestRisk 𝒢 f n + t * lineScale f f' n}

/-- $\Phi_n=\sup_{t\ge0}\big[\sqrt{\tfrac43\log N_n(t)/\log m_0}-t\big]$. -/
def lineValue (𝒢 : Set (ℝ × ℝ)) (f f' : ℝ → ℝ) (n : ℕ) : ℝ :=
  ⨆ t : {t : ℝ // 0 ≤ t}, (√(4 / 3 * (log (lineLevel 𝒢 f f' n t) / log (lineCount f' n))) - t)

/-- What hindsight gains on this sample, in units of $\gamma_n$. -/
def lineGain {n : ℕ} (𝒢 : Set (ℝ × ℝ)) (f f' : ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  (bestRisk 𝒢 f n - bestLoss 𝒢 f X) / lineScale f f' n

/-- **Goal 7.** The formula on ℝ and [0,∞). It is a lower bound for every density in H¹, and exact
under a log-moment of order 1/4, which the integer menu does not need. -/
def FormulaLine : Prop := ∀ Ω ∈ lineDomains, ∀ f f' : ℝ → ℝ, LineH1 Ω f f' →
  ∀ 𝒢 ∈ lineFamilies Ω,
    (∀ n, 0 < n → Integrable (bestLoss (n := n) 𝒢 f) (sampleLaw f n)) ∧
    (∀ᶠ n in atTop, BddAbove (range fun t : {t : ℝ // 0 ≤ t} =>
      √(4 / 3 * (log (lineLevel 𝒢 f f' n t) / log (lineCount f' n))) - t)) ∧
    Tendsto (fun n : ℕ => ∫ X, max (lineValue 𝒢 f f' n - lineGain 𝒢 f f' X) 0 ∂sampleLaw f n)
      atTop (𝓝 0) ∧
    (LogMoment f (1/4) ∨ 𝒢 = integerGrids →
      Tendsto (fun n : ℕ => ∫ X, |lineGain 𝒢 f f' X - lineValue 𝒢 f f' n| ∂sampleLaw f n)
        atTop (𝓝 0) ∧
      Tendsto (fun n => gain 𝒢 f n / lineScale f f' n - lineValue 𝒢 f f' n) atTop (𝓝 0))

/-- **Goal 8.** Under (S) hindsight is worth exactly $\gamma_n$, for each family of grids. -/
def HindsightLine : Prop := ∀ Ω ∈ lineDomains, ∀ f f' : ℝ → ℝ, LineH1 Ω f f' → HalfSmooth Ω f' →
  ∀ 𝒢 ∈ lineFamilies Ω, LogMoment f (1/4) ∨ 𝒢 = integerGrids →
    Tendsto (fun n => gain 𝒢 f n / lineScale f f' n) atTop (𝓝 1)

/-- **Goal 9.** The limit points always lie in $[0,2/\sqrt3]$, and they fill it for one density on
ℝ, for free and for fixed origin, and for one density on [0,∞) with f(0) > 0. -/
def LimitPointsLine : Prop :=
  (∀ Ω ∈ lineDomains, ∀ f f' : ℝ → ℝ, LineH1 Ω f f' → ∀ 𝒢 ∈ lineFamilies Ω,
    LogMoment f (1/4) ∨ 𝒢 = integerGrids → ∀ c,
      MapClusterPt c atTop (fun n => gain 𝒢 f n / lineScale f f' n) → c ∈ Icc 0 (2 / √3)) ∧
  (∃ f f' : ℝ → ℝ, LineH1 univ f f' ∧ HasCompactSupport f ∧
    ∀ 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))), ∀ c ∈ Icc 0 (2 / √3),
      MapClusterPt c atTop fun n => gain 𝒢 f n / lineScale f f' n) ∧
  ∃ f f' : ℝ → ℝ, LineH1 (Ici 0) f f' ∧ HasCompactSupport f ∧ 0 < f 0 ∧
    ∀ c ∈ Icc 0 (2 / √3), MapClusterPt c atTop fun n => gain fixedGrids f n / lineScale f f' n

end OracleCount.RegularSecond
