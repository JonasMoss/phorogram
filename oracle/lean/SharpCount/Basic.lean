module

public import SharpRisk.Main
public import GeneralPilot.Basic
public import Count.Comparator

/-! # Shared definitions for the sharp count and the bin contents on [0,1]

The proof is in `oracle/notes/sharp-count-lean.md`. An up-crossing is an observation at which the
empirical count passes the fitted count. Their number depends on the histogram only, and it bounds
the number of occupied bins. Tube mass measures the time that the two counts are close. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n : ℕ} {f : ℝ → ℝ}

/-- Events of probability tending to one, for samples from f. -/
def WHP (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
    (sampleLaw f n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, P n X

/-- Empirical count before x minus fitted count. -/
def gap (X : Fin n → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  n * (leftCDF X x - ∫ z in (0:ℝ)..x, histogram X B z)

/-- The up-crossings with observation in I. -/
def ups (X : Fin n → ℝ) (B : Bins) (I : Set ℝ) : ℕ :=
  Set.ncard {i : Fin n | X i ∈ I ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0}

/-- The histogram has excess loss at most e in units of n^{-2/3}. -/
def Excess (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (e : ℝ) : Prop :=
  FreePartition B ∧ (n:ℝ) * histLoss f X B ≤ n * oracleLoss f X + e * (n:ℝ)^(1/3:ℝ)

/-- The triangular kernel of width a. -/
def tri (a x : ℝ) : ℝ := max 0 (1 - |x| / a) / a

/-- Condition (P'). -/
def CloseP (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  (∀ n X, MemLp (g n X) 2 unitVol) ∧ ∀ ε : ℝ, 0 < ε →
    WHP f fun n X => (n:ℝ)^(1/3:ℝ) * √(sqDist (g n X) f) ≤ ε

/-- Up-crossings of a curve on the unit window, before rescaling. -/
def unitUps (ε β : ℝ) (τ : Finset ℝ) (u : ℝ → ℝ) (D : Set ℝ) : ℕ :=
  Set.ncard {t | t ∈ τ ∧ t ∈ D ∧ preState ε τ t - u t ∈ Ioc (-ε) 0 ∧
    (β = 0 ∨ (preState ε τ t - u t < -β*ε ∧ β*ε < preState ε τ t + ε - u t))}

/-- Tube mass of the step i → j, for slope a₁, density b, cell width δ and tube width a. -/
def tubeStep (a a₁ b δ : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  b * δ * ∑ l ∈ Finset.Ico i j, tri a
    (√(b*δ) * ((∑ p ∈ Finset.Ico i l, g p) -
        ((l:ℝ)-i)/((j:ℝ)-i) * ∑ p ∈ Finset.Ico i j, g p) -
      a₁/2 * (((l:ℝ)-i)*δ) * (((j:ℝ)-l)*δ))

/-- Expected optimum of the cost plus η times the tube mass. -/
def tiltRisk (a a₁ b δ η : ℝ) (m : ℕ) : ℝ :=
  ∫ g, opt (fun i j => modelCost a₁ b δ g i j + η * tubeStep a a₁ b δ g i j) m ∂gaussLaw

/-- Tube mass of the cells i, …, j-1 of block J taken as one bin. -/
def blockTube (a : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J i j : ℕ) : ℝ :=
  ∑ l ∈ Finset.Ico i j, (n:ℝ)^(1/3:ℝ) * (prim f (node N m J (l+1)) - prim f (node N m J l)) *
    tri a ((n:ℝ)^(2/3:ℝ) * (sampleMass X (node N m J i) (node N m J l) -
      (node N m J l - node N m J i) * sampleHeight X (node N m J i) (node N m J j)))

def tiltOpt (a η : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J : ℕ) : ℝ :=
  opt (fun i j => blockCost f X N m J i j + η * blockTube a f X N m J i j) m

/-- Tube mass of a histogram on an interval. -/
def histTube (a : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (l r : ℝ) : ℝ :=
  ∫ x in l..r, tri a (gap X B x / (n:ℝ)^(1/3:ℝ)) * ((n:ℝ)^(1/3:ℝ) * f x)

end OracleCount.SharpCount
