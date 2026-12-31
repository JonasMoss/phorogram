module
public import GeneralPilot.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic

/-! Histograms with a fixed number k of fitted bins, least squares.
See oracle/entries/bin-number.md, Theorem 1. Bins are half open, so an observation at the
point 1 is not counted. This has probability zero. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot
variable {k n : ℕ}

/-- A positive and continuously differentiable probability density on [0,1]. -/
structure Density (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 f (Icc 0 1)
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  mass : (∫ x in (0:ℝ)..1, f x) = 1

/-- The cuts 0 = t 0 < t 1 < ... < t k = 1 of k bins of width at least w. -/
def Cuts (k : ℕ) (w : ℝ) : Set (Fin (k+1) → ℝ) :=
  {t | t 0 = 0 ∧ t (Fin.last k) = 1 ∧ ∀ i : Fin k, w ≤ t i.succ - t i.castSucc}

/-- The width of bin i. -/
def width (t : Fin (k+1) → ℝ) (i : Fin k) := t i.succ - t i.castSucc

/-- The histogram with height c i on [t i, t (i+1)). -/
def step (t : Fin (k+1) → ℝ) (c : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, (Ico (t i.castSucc) (t i.succ)).indicator (fun _ => c i) x

/-- The histogram of the sample X: each height is the fraction of the observations in the bin
divided by its width. -/
def fitted (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) : ℝ → ℝ :=
  step t fun i => sampleMass X (t i.castSucc) (t i.succ) / width t i

/-- The histogram whose heights are the averages of f over the bins. -/
def average (f : ℝ → ℝ) (t : Fin (k+1) → ℝ) : ℝ → ℝ :=
  step t fun i => (∫ x in t i.castSucc..t i.succ, f x) / width t i

/-- Integrated squared error. -/
def loss (f g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (g x - f x)^2

/-- The least squares training score, ∫ g² minus twice the sample mean of g. -/
def score (X : Fin n → ℝ) (g : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..1, g x^2) - 2 * ((∑ i, g (X i)) / n)

/-- The mean of the score of a fixed g on new data. -/
def test (f g : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..1, g x^2) - 2 * ∫ x in (0:ℝ)..1, g x * f x

/-- The criterion D has a unique and well determined minimum over the cuts of k bins: s has all
bins wider than w, every other choice of cuts has a larger value, and the second derivative of D
at s is positive in every direction that moves the interior cuts. -/
structure BestFor (D : (Fin (k+1) → ℝ) → ℝ) (w : ℝ) (s : Fin (k+1) → ℝ) : Prop where
  left : s 0 = 0
  right : s (Fin.last k) = 1
  wide : ∀ i : Fin k, w < s i.succ - s i.castSucc
  unique : ∀ t ∈ Cuts k w, t ≠ s → D s < D t
  curved : ∀ v : Fin (k+1) → ℝ, v 0 = 0 → v (Fin.last k) = 0 → v ≠ 0 →
    0 < iteratedDeriv 2 (fun r : ℝ => D (s + r • v)) 0

/-- The best k-bin histogram for the integrated squared error is unique and well determined. -/
abbrev BestCuts (f : ℝ → ℝ) (k : ℕ) (w : ℝ) (s : Fin (k+1) → ℝ) : Prop :=
  BestFor (fun t : Fin (k+1) → ℝ => loss f (average f t)) w s

/-- A measurable choice of cuts whose training score S is within e of the best. -/
structure FitsFor (S : (Fin n → ℝ) → (Fin (k+1) → ℝ) → ℝ) (w e : ℝ)
    (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : Prop where
  meas : Measurable T
  mem : ∀ X, T X ∈ Cuts k w
  near : ∀ X, ∀ t ∈ Cuts k w, S X (T X) ≤ S X t + e

/-- A measurable choice of cuts whose least squares score is within e of the best. -/
abbrev Fits (w e : ℝ) (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : Prop :=
  FitsFor (fun X t => score X (fitted X t)) w e T

/-- The expected loss of the fitted histogram. -/
def meanLoss (f : ℝ → ℝ) (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : ℝ :=
  ∫ X, loss f (fitted X (T X)) ∂sampleLaw f n

/-- The expected gap between test and training score of the fitted histogram. -/
def meanGap (f : ℝ → ℝ) (T : (Fin n → ℝ) → Fin (k+1) → ℝ) : ℝ :=
  ∫ X, (test f (fitted X (T X)) - score X (fitted X (T X))) ∂sampleLaw f n

end OracleCount.FactorFour
