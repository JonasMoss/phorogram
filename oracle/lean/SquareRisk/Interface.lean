module

public import RoughRisk.Final

/-! # Densities without a bound: the statements

Written proofs: `oracle/explore/square.md`. The class is: f⁴ is integrable, and f² has a finite
roughness of some order p > 2/3 (`RoughLE (sq f) p V`). The first condition is part of the second on
paper. Here it is stated, since the integral of a function that is not integrable is 0 in Lean. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk

/-- A density on [0,1] with an integrable fourth power. It need not be bounded. -/
structure QDens (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  four : MemLp f 4 unitVol
  mass : ∫ x in (0:ℝ)..1, f x = 1

/-- The square of f. -/
def sq (f : ℝ → ℝ) (x : ℝ) : ℝ := f x ^ 2

/-- f has a slope almost everywhere that it is positive, and the limit is finite. -/
structure Sloped (f : ℝ → ℝ) : Prop where
  at_pos : ∀ᵐ x ∂unitVol, 0 < f x → SlopeAt f x (RoughRisk.slope f x)
  meas : AEStronglyMeasurable (RoughRisk.slope f) unitVol
  int : Integrable (roughRate f) unitVol

/-! ### The best bins -/

/-- Section 3, the slope. At almost every zero the square is flat. -/
def SquareSlope : Prop := ∀ f, QDens f → NoGather (sq f) →
  Sloped f ∧ ∀ᵐ x ∂unitVol, f x = 0 → SlopeAt (sq f) x 0

/-- The best bins of one block have the limit of the model. -/
def SquareBlock : Prop := ∀ f, QDens f → ∀ T k : ℕ, 0 < T → 0 < k → ∀ x ∈ Ioo (0:ℝ) 1, ∀ d,
  SlopeAt f x d → Tendsto (fun n : ℕ => ∫ X, blockOpt f X (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊
      ∂iidLaw (densLaw f) n) atTop (𝓝 (modelRisk |d| (f x) (1/k) (T*k)))

/-- The lower bound for the best bins. -/
def SquareLower : Prop := ∀ f, QDens f → Sloped f → ∀ ε, 0 < ε →
  ∀ᶠ n : ℕ in atTop, roughLimit f - ε ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n

/-- The upper bound for the best bins. -/
def SquareUpper : Prop := ∀ f, QDens f → NoGather (sq f) → Sloped f →
  (∀ᵐ x ∂unitVol, f x = 0 → SlopeAt (sq f) x 0) → ∀ ε, 0 < ε →
  ∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n ≤ roughLimit f + ε

/-! ### The rule

For a level j the point x lies in the dyadic interval (`lo j x`, `lo j x` + 2^(-j)]. m is the size of
one half of the sample. -/

/-- The left end of the dyadic interval of x at level j. -/
def lo (j : ℕ) (x : ℝ) : ℝ := ((⌈2^j * x⌉ : ℤ) - 1 : ℝ) / 2^j

/-- The mean number of observations in it. -/
def cnt (f : ℝ → ℝ) (m j : ℕ) (x : ℝ) : ℝ := m * ∫ y in lo j x..(lo j x + (1/2)^j), f y

/-- The number u = N / (m^(4/3) w²). -/
def rel (f : ℝ → ℝ) (m j : ℕ) (x : ℝ) : ℝ := cnt f m j x / ((m:ℝ)^(4/3:ℝ) * ((1/2)^j)^2)

/-- The price of a step, K (1 + log(1+u)) N / (m² w). -/
def toll (f : ℝ → ℝ) (K m j : ℕ) (x : ℝ) : ℝ :=
  K * (1 + Real.log (1 + rel f m j x)) * cnt f m j x / ((m:ℝ)^2 * (1/2)^j)

/-- The squared error of the best line on (l,r]. The step of f on this interval is at most this. -/
def lineErr (f : ℝ → ℝ) (l r : ℝ) : ℝ := ⨅ c : ℝ × ℝ, ∫ y in l..r, (f y - c.1 - c.2 * y)^2

/-- The first level: about m^(1/3) / K pieces. -/
def start (K m : ℕ) : ℕ := Nat.log 2 ⌊(m:ℝ)^(1/3:ℝ) / K⌋₊

/-- The sum S(x) of step 3, over the levels from `start K m` on. -/
def stepSum (f : ℝ → ℝ) (K m : ℕ) (x : ℝ) : ℝ≥0∞ := ∑' j, if start K m ≤ j then
  ENNReal.ofReal ((m:ℝ)^(2/3:ℝ) * 2^j * min (lineErr f (lo j x) (lo j x + (1/2)^j)) (toll f K m j x))
  else 0

/-- The sum F(x) of step 3, over all levels. -/
def falseSum (f : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ≥0∞ := ∑' j,
  ENNReal.ofReal (rel f m j x * min (cnt f m j x ^ 2) ((1 + rel f m j x) ^ (-3:ℤ)))

/-- What the rule needs to know about f: Lemmas 5 and 6, and (F4). -/
structure Cheap (f : ℝ → ℝ) : Prop where
  steps : ∀ K : ℕ, 0 < K → Tendsto (fun m => ∫⁻ x, stepSum f K m x ∂unitVol) atTop (𝓝 0)
  false : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ m : ℕ, 0 < m → ∫⁻ x, falseSum f m x ∂unitVol ≤ C
  moment : ∃ δ : ℝ, 0 < δ ∧ Integrable (fun x => f x ^ (4+δ)) unitVol

/-- Steps 2 and 3. -/
def SquareCheap : Prop := ∀ f p V, QDens f → 2/3 < p → RoughLE (sq f) p V → Cheap f

/-- Steps 1 and 4: the first estimate. -/
def SquarePilot : Prop := ∃ q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ,
  (∀ n, L2Pilot (q n)) ∧ ∀ f, QDens f → Cheap f → PilotRisk f q

end OracleCount.SquareRisk
