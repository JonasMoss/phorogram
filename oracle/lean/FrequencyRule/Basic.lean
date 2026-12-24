module

public import SharpRisk.Main
public import GeneralPilot.CV

/-! # A penalized histogram with the oracle's constant: definitions

The penalty of a histogram h is its energy at the cosine frequencies above m. The number m is a
power of two of size at most n^{1/3}, chosen from the same sample by least-squares cross-validation
of the cosine series estimate. See `Plan.md` for the proof. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FrequencyRule
open GeneralPilot SharpRisk

/-- The projection kernel of the frequencies 0, …, m. -/
def cosKer (m : ℕ) (x t : ℝ) : ℝ :=
  1 + ∑ k ∈ Finset.range m, 2 * Real.cos (Real.pi * (k+1) * x) * Real.cos (Real.pi * (k+1) * t)

/-- The part of h at the frequencies 0, …, m. -/
def lowPart (m : ℕ) (h : ℝ → ℝ) : ℝ → ℝ := kerOp (cosKer m) h

/-- The energy of h at the frequencies above m. -/
def highEnergy (m : ℕ) (h : ℝ → ℝ) : ℝ := sqDist h (lowPart m h)

/-- n^{1/3}. -/
def cbrt (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)

/-- The candidates are m = 2^j for j < cosLevels n. They are at most n^{1/3} for n ≥ 1. -/
def cosLevels (n : ℕ) : ℕ := Nat.log 2 ⌊cbrt n⌋₊ + 1

/-- s chooses, measurably, a number of frequencies with the smallest cross-validation score. -/
structure FreqSelect (n : ℕ) (s : (Fin n → ℝ) → Fin (cosLevels n)) : Prop where
  meas : ∀ j, MeasurableSet {X | s X = j}
  min : ∀ X (j : Fin (cosLevels n)),
    cvScore (cosKer (2^(s X : ℕ))) X ≤ cvScore (cosKer (2^(j : ℕ))) X

/-- n^{1/3}/m. -/
def ratio (n m : ℕ) : ℝ := cbrt n / m

/-- The bound on the length of the bins. -/
def maxBin (n m : ℕ) : ℝ := ratio n m ^ (1/4:ℝ) / cbrt n

/-- The partitions of [0,1] with bins of length at most w. -/
def Short (w : ℝ) (B : Bins) : Prop := FreePartition B ∧ ∀ e ∈ B, e.2 - e.1 ≤ w

/-- **The penalized least squares criterion** ∫ h² - 2 ∫ h dF_n + Λ · (energy of h above m) of the
histogram h with partition B. -/
def penCrit {n : ℕ} (X : Fin n → ℝ) (m : ℕ) (Λ : ℝ) (B : Bins) : ℝ :=
  (∫ x in (0:ℝ)..1, histogram X B x ^ 2) - 2 * ((∑ i, histogram X B (X i)) / n) +
    Λ * highEnergy m (histogram X B)

/-- B minimizes the criterion up to τ over the partitions with bins of length at most `maxBin`. -/
def PenFit {n : ℕ} (X : Fin n → ℝ) (m : ℕ) (Λ τ : ℝ) (B : Bins) : Prop :=
  Short (maxBin n m) B ∧ ∀ C, Short (maxBin n m) C → penCrit X m Λ B ≤ penCrit X m Λ C + τ

/-- The same for the penalty alone: h is closest to its own first m frequencies. -/
def LowFit {n : ℕ} (X : Fin n → ℝ) (m : ℕ) (τ : ℝ) (B : Bins) : Prop :=
  Short (maxBin n m) B ∧ ∀ C, Short (maxBin n m) C →
    highEnergy m (histogram X B) ≤ highEnergy m (histogram X C) + τ

/-- The limit of the scaled oracle risk. -/
def limitRisk (f : ℝ → ℝ) : ℝ := sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)

end OracleCount.FrequencyRule
