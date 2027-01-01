module

public import JumpRisk.Oracle.Average
public import JumpRisk.Fit

/-! # Densities rougher than bounded variation: the statements

Written proofs: `oracle/explore/rule-for-rough-densities.md`. With b(I)² = ∫_I (f - mean)² (`bias`):

* `RoughLE f p V`: the sum of (b(I)/|I|^(1/2))^p |I|^(1-p) is at most V for all disjoint families of
  intervals in [0,1]. p = 2 is H¹, p = 1 is bounded variation.
* `NoGather f`: condition (A). The sum of b(I)^(2/3) is small if the total length is small.
* `Graded f`: condition (D). It is summable along the lengths 2^(-i).
* `SlopeAt f x d`: f has the slope d at x in the mean square sense. `slope f` is this slope.

The densities are bounded and given on the line (`BDens`). Only their values on [0,1] matter. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

/-- A finite family of disjoint intervals (l,r] in [0,1]. -/
structure Family (S : Finset (ℝ × ℝ)) : Prop where
  sub : ∀ I ∈ S, 0 ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ 1
  disj : (S : Set (ℝ × ℝ)).PairwiseDisjoint fun I => Ioc I.1 I.2

/-- The total length. -/
def len (S : Finset (ℝ × ℝ)) : ℝ := ∑ I ∈ S, (I.2 - I.1)

/-- The sum of b(I)^(2/3). -/
def rough (f : ℝ → ℝ) (S : Finset (ℝ × ℝ)) : ℝ := ∑ I ∈ S, bias f I.1 I.2 ^ (1/3:ℝ)

/-- **The roughness of order p** is at most V. -/
def RoughLE (f : ℝ → ℝ) (p V : ℝ) : Prop := ∀ S, Family S →
  ∑ I ∈ S, (bias f I.1 I.2 / (I.2 - I.1)) ^ (p/2) * (I.2 - I.1) ^ (1-p) ≤ V

/-- **Condition (A).** Roughness does not gather on sets of length 0. -/
def NoGather (f : ℝ → ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ η, 0 < η ∧ ∀ S, Family S → len S ≤ η → rough f S ≤ ε

/-- **Condition (D).** The bounds for the lengths 2^(-i) have a finite sum. -/
def Graded (f : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, Summable a ∧ ∀ i S, Family S → len S ≤ (1/2:ℝ) ^ i → rough f S ≤ a i

/-- **The slope of f at x in the mean square sense.** -/
def SlopeAt (f : ℝ → ℝ) (x d : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (∫ y in (x-r)..(x+r), (f y - f x - d * (y-x)) ^ 2) / r ^ 3) (𝓝[>] 0) (𝓝 0)

open Classical in
/-- The mean square slope, and 0 where there is none. -/
def slope (f : ℝ → ℝ) (x : ℝ) : ℝ := if h : ∃ d, SlopeAt f x d then h.choose else 0

/-- The limit C ∫ (f |slope|)^(2/3). -/
def roughRate (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x * |slope f x|) ^ (2/3:ℝ)
def roughLimit (f : ℝ → ℝ) : ℝ := sharpC * ∫ x in (0:ℝ)..1, roughRate f x

/-! ### The parts of the proof -/

/-- Lemma 1. -/
def SlopeExists : Prop := ∀ f M, BDens f M → NoGather f →
  (∀ᵐ x ∂unitVol, SlopeAt f x (slope f x)) ∧ AEStronglyMeasurable (slope f) unitVol ∧
    Integrable (roughRate f) unitVol

/-- The first estimate. It is the one for bounded variation. -/
def RoughPilot : Prop := ∃ q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ,
  (∀ f, BVDensity f → PilotRisk f q) ∧
  ∀ f M, BDens f M → Graded f → (∀ᵐ x ∂unitVol, SlopeAt f x (slope f x)) → PilotRisk f q

/-- The best bins of one block have the limit of the model. -/
def BlockLimit : Prop := ∀ f M, BDens f M → ∀ T k : ℕ, 0 < T → 0 < k → ∀ x ∈ Ico (0:ℝ) 1, ∀ d,
  SlopeAt f x d → Tendsto (fun n : ℕ => ∫ X, blockOpt f X (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊
      ∂iidLaw (densLaw f) n) atTop (𝓝 (modelRisk |d| (f x) (1/k) (T*k)))

/-- The lower bound for the best bins. It needs the slope only. -/
def RoughLower : Prop := ∀ f M, BDens f M → (∀ᵐ x ∂unitVol, SlopeAt f x (slope f x)) →
  AEStronglyMeasurable (slope f) unitVol → Integrable (roughRate f) unitVol → ∀ ε, 0 < ε →
  ∀ᶠ n : ℕ in atTop, roughLimit f - ε ≤ (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n

/-- The upper bound for the best bins. -/
def RoughUpper : Prop := ∀ f M, BDens f M → NoGather f → (∀ᵐ x ∂unitVol, SlopeAt f x (slope f x)) →
  AEStronglyMeasurable (slope f) unitVol → Integrable (roughRate f) unitVol → ∀ ε, 0 < ε →
  ∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂iidLaw (densLaw f) n ≤ roughLimit f + ε

end OracleCount.RoughRisk
