module

public import SquareRisk.Final
public import TameBins.Definable

/-! # Tame densities: the statements

Written proofs: `oracle/entries/roughness.md`, Theorem 4 and Lemma 3, and `oracle/explore/square.md`, Theorem 2
and Lemma 0. For densities that are definable in an o-minimal structure the limits hold with no condition on the
roughness, also if the integral J is infinite. -/

open MeasureTheory Set Filter FirstOrder
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk RoughRisk SquareRisk

/-- A square integrable density on [0,1]. If f is not in L² then every histogram has infinite loss, which Lean's
integral does not show. -/
structure L2Dens (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  two : MemLp f 2 unitVol
  mass : ∫ x in (0:ℝ)..1, f x = 1

/-- The rate (f |f'|)^(2/3), with the ordinary derivative. -/
def rate (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x * |deriv f x|) ^ (2/3:ℝ)

/-- J = ∫ (f |f'|)^(2/3) over [0,1]. -/
def J (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, rate f x

/-- Increasing or decreasing. -/
def Mono (h : ℝ → ℝ) (s : Set ℝ) : Prop := MonotoneOn h s ∨ AntitoneOn h s

/-- [0,1] has finitely many cuts, and f² and its derivative are monotone between them. -/
def Pieces (f : ℝ → ℝ) : Prop := ∃ E : Finset ℝ, ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
  Disjoint (Ioo a b) (E : Set ℝ) → DifferentiableOn ℝ f (Ioo a b) ∧ Mono (sq f) (Ioo a b) ∧
    Mono (deriv (sq f)) (Ioo a b)

/-- [0,1] has finitely many cuts, and f is monotone between them. -/
def MonoPieces (f : ℝ → ℝ) : Prop := ∃ E : Finset ℝ, ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
  Disjoint (Ioo a b) (E : Set ℝ) → Mono f (Ioo a b)

/-- The least mean loss of a partition that is fixed before the data. -/
def fixedLoss (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B}, ∫ X, histLoss f X B.val ∂GeneralPilot.sampleLaw f n

/-- The constant of the best bins fixed before the data. -/
def fixedC : ℝ := (3/4)^(2/3:ℝ)

/-! ### The parts -/

/-- Part 1: definable functions have pieces, and are measurable. -/
def TamePieces.{u, v} : Prop := ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], TameBins.OMinimal L →
  ∀ f, TameBins.DefinableFun L f → Measurable f ∧ Pieces f ∧ MonoPieces f

/-- Part 2: with such pieces a finite J gives f⁴ integrable and condition (A) for f². -/
def PiecesCheap : Prop := ∀ f, L2Dens f → Pieces f → Integrable (rate f) unitVol →
  QDens f ∧ NoGather (sq f)

/-- Part 2, Lemma 0: for finitely many monotone pieces, the class F is an integrable power above 4. -/
def PiecesPower : Prop := ∀ f, QDens f → MonoPieces f →
  ((∃ p V, 2/3 < p ∧ RoughLE (sq f) p V) ↔
    ∃ δ : ℝ, 0 < δ ∧ Integrable (fun x => f x ^ (4+δ)) unitVol)

/-- Part 3: if J is infinite, the best bins after the data lose the rate. -/
def LowerInfinite : Prop := ∀ f, L2Dens f → (∀ᵐ x ∂unitVol, DifferentiableAt ℝ f x) →
  ¬ Integrable (rate f) unitVol →
  Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop atTop

/-- Part 4: the best bins fixed before the data, for the class of `squareBest`. -/
def SquareFixed : Prop := ∀ f, QDens f → NoGather (sq f) →
  Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedLoss f n) atTop
    (𝓝 (fixedC * ∫ x in (0:ℝ)..1, roughRate f x))

/-- **The goal.** For every square integrable definable density on [0,1] the best bins after the data have the limit
C J, and the best bins before the data c₀ J. If J is infinite, both limits are infinite. -/
def TameLimit.{u, v} : Prop := ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], TameBins.OMinimal L →
  ∀ f, TameBins.DefinableFun L f → (∀ x, 0 ≤ f x) → MemLp f 2 unitVol → ∫ x in (0:ℝ)..1, f x = 1 →
  (Integrable (rate f) unitVol →
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop
      (𝓝 (sharpC * J f)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedLoss f n) atTop (𝓝 (fixedC * J f))) ∧
  (¬ Integrable (rate f) unitVol →
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * fixedLoss f n) atTop atTop)

end OracleCount.TameRisk
