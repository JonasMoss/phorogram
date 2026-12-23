module

public import SharpRisk.FewBins

/-! # Shared definitions for the risk and the count on grids with G ~ λ n^{1/3}

The proofs are in `oracle/notes/grid-general.md`, sections 2 and 3. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {n : ℕ}

/-- c(a,b,δ), the mean cost per unit length on a lattice of mesh δ. -/
def gridC (a b δ : ℝ) : ℝ := ⨅ m : {m : ℕ // 0 < m}, modelRisk a b δ m.1 / (m.1 * δ)

/-- The end errors of a block: R_J in Lemma A3. -/
def endErr (f : ℝ → ℝ) (X : Fin n → ℝ) (z D : ℝ) (m : ℕ) : ℝ :=
  (⨆ j : Fin m, n * massErr f X z (pt z D (j+1)) ^ 2 / ((j+1) * D)) +
    ⨆ i : Fin m, n * massErr f X (pt z D i) (pt z D m) ^ 2 / ((m - i) * D)

open scoped Classical in
def gridMinOf (f : ℝ → ℝ) (G : ℕ) (X : Fin n → ℝ) : ℝ :=
  ⨅ B : ↥(gridPartitions G), if GridFit f X G B.val then (occupied X B.val : ℝ) else n

open scoped Classical in
def gridMaxOf (f : ℝ → ℝ) (G : ℕ) (X : Fin n → ℝ) : ℝ :=
  ⨆ B : ↥(gridPartitions G), if GridFit f X G B.val then (occupied X B.val : ℝ) else 0

/-- Cost of the cells i, …, j-1 in the lattice model. -/
def latCost (θ : ℝ) (ξ : ℕ → ℝ) (i j : ℕ) : ℝ := modelCost (√θ) 1 1 ξ i j

/-- Every split at e with at most M cells on each side is a strict gain. -/
def Forced (c : ℕ → ℕ → ℝ) (M e : ℕ) : Prop :=
  ∀ i j, i < e → e < j → e ≤ i + M → j ≤ e + M → c i e + c e j < c i j

/-- Least cost from i to j. -/
def optBetween (c : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := opt (fun a b => c (i+a) (i+b)) (j - i)

/-- The event B_R^+ with centre o: forced sites within R on both sides, and avoiding o is worse.
Avoiding o means that some step (i,j) jumps over it. -/
def Through (c : ℕ → ℕ → ℝ) (o R : ℕ) : Prop :=
  ∃ d₁ d₂, d₁ < o ∧ o < d₂ ∧ o ≤ d₁ + R ∧ d₂ ≤ o + R ∧ Forced c (R^2) d₁ ∧ Forced c (R^2) d₂ ∧
    ∀ i j, d₁ ≤ i → i < o → o < j → j ≤ d₂ →
      optBetween c d₁ d₂ < optBetween c d₁ i + c i j + optBetween c j d₂

/-- The event B_R^-. -/
def Around (c : ℕ → ℕ → ℝ) (o R : ℕ) : Prop :=
  ∃ d₁ d₂, d₁ < o ∧ o < d₂ ∧ o ≤ d₁ + R ∧ d₂ ≤ o + R ∧ Forced c (R^2) d₁ ∧ Forced c (R^2) d₂ ∧
    optBetween c d₁ d₂ < optBetween c d₁ o + optBetween c o d₂

/-- The function of Theorem B, defined before f. -/
def psi (θ : ℝ) : ℝ := limsup (fun R : ℕ =>
  gaussLaw.real {ξ | Through (latCost θ ξ) (R + R^2) R}) atTop

end OracleCount.GridGeneral
