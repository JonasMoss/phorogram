module

public import SharpRisk.Main

/-! # The taut string histogram: definitions

The string is the shortest path from (0,0) to (1,1) in the tube of radius ε around the empirical
distribution function. It is given by its bins B and its slopes v. The histogram has the same bins
and the empirical masses as heights. See `Plan.md` for the proof. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {n : ℕ}

/-- The empirical distribution function: the share of observations ≤ x. -/
def upCdf (X : Fin n → ℝ) (x : ℝ) : ℝ := (∑ i, if X i ≤ x then (1:ℝ) else 0) / n

/-- Its left limit: the share of observations < x. -/
def loCdf (X : Fin n → ℝ) (x : ℝ) : ℝ := (∑ i, if X i < x then (1:ℝ) else 0) / n

/-- The step function with value v e on the bin e. -/
def stepFn (B : Bins) (v : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => v e) x

/-- The path with slope `stepFn B v`. -/
def path (B : Bins) (v : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, stepFn B v t

/-- The path with bins B and slopes v is the taut string of radius ε: it runs from 0 to 1 inside
the tube, turns up only at the upper wall and turns down only at the lower wall. -/
structure IsString (X : Fin n → ℝ) (ε : ℝ) (B : Bins) (v : ℝ × ℝ → ℝ) : Prop where
  part : FreePartition B
  last : path B v 1 = 1
  low : ∀ x ∈ Ioo (0:ℝ) 1, upCdf X x - ε ≤ path B v x
  high : ∀ x ∈ Ioo (0:ℝ) 1, path B v x ≤ loCdf X x + ε
  turn : ∀ e ∈ B, ∀ e' ∈ B, e.2 = e'.1 →
    (v e < v e' ∧ path B v e.2 = loCdf X e.2 + ε) ∨ (v e' < v e ∧ path B v e.2 = upCdf X e.2 - ε)

/-- The empirical mass of the bin e. An observation at an edge belongs to the taller bin. -/
def tallMass (X : Fin n → ℝ) (B : Bins) (v : ℝ × ℝ → ℝ) (e : ℝ × ℝ) : ℝ := by
  classical exact
  (∑ i, if X i ∈ Icc e.1 e.2 ∧ ∀ e' ∈ B, X i ∈ Icc e'.1 e'.2 → v e' ≤ v e then (1:ℝ) else 0) / n

/-- **The taut string histogram**: the height of a bin is its empirical mass over its length. -/
def tautHist (X : Fin n → ℝ) (B : Bins) (v : ℝ × ℝ → ℝ) : ℝ → ℝ :=
  stepFn B fun e => tallMass X B v e / (e.2 - e.1)

/-- [0,1] is a finite union of intervals on which f is monotone. -/
def PiecewiseMonotone (f : ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (t : ℕ → ℝ), Monotone t ∧ t 0 = 0 ∧ t k = 1 ∧
    ∀ i < k, MonotoneOn f (Icc (t i) (t (i+1))) ∨ AntitoneOn f (Icc (t i) (t (i+1)))

/-- The condition on the radius: ε_n is of larger order than n^{-2/3} and at most of order
n^{-1/2}. -/
structure Radius (ε : ℕ → ℝ) : Prop where
  large : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ε n) atTop atTop
  small : ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, ε n ≤ c * (n:ℝ)^(-(1/2):ℝ)

/-- ∫ (f |f'|)^{2/3}. -/
def roughness (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)

end OracleCount.TautString
