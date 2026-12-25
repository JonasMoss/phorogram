module

public import TameBins.WindowLaw
import Mathlib.Tactic

/-!
# The contents law at index 3/2: statements on the unit interval

The written proof is `oracle/notes/contents-high.md`, section 3. The statements are uniform in the
density: the constants come before it.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount

/-- A density on [0,1] that is C¹ and positive, with a derivative without zeros. -/
structure Smooth01 (φ : ℝ → ℝ) : Prop where
  h1 : H1Density φ
  smooth : ContDiffOn ℝ 1 φ (Icc 0 1)
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < φ x
  slope : ∀ x ∈ Icc (0:ℝ) 1, derivWithin φ (Icc 0 1) x ≠ 0

/-- Distance at most σ in C¹[0,1]. -/
def C1Near (φ g : ℝ → ℝ) (σ : ℝ) : Prop := ∀ x ∈ Icc (0:ℝ) 1,
  |g x - φ x| ≤ σ ∧ |derivWithin g (Icc 0 1) x - derivWithin φ (Icc 0 1) x| ≤ σ

/-- Block A. `dens_tube` on [0,1], for one interval, with `n₀` before the density. -/
def TubeUnif : Prop := ∀ Λ δ lo : ℝ, 0 ≤ Λ → 0 < δ → 0 < lo → ∃ a₀ : ℝ, 0 < a₀ ∧
  ∀ a, 0 < a → a ≤ a₀ → ∃ n₀ : ℕ, ∀ (f g : ℝ → ℝ) (hi l r : ℝ), Dens f g → Spot f lo hi 0 1 →
    0 ≤ l → l ≤ r → r ≤ 1 → ∀ n ≥ n₀, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ I, Ioo l r ⊆ I → I ⊆ Icc l r →
          |(ups X B I : ℝ) - (n:ℝ)^(1/3:ℝ)*histTube a f X B l r| ≤ R X

/-- Block A. `dens_robust` on [0,1], with `n₀` before the density. -/
def RobustUnif : Prop := ∀ Λ δ lo : ℝ, 0 ≤ Λ → 0 < δ → 0 < lo → ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ n₀ : ℕ,
  ∀ (f g : ℝ → ℝ) (hi : ℝ), Dens f g → Spot f lo hi 0 1 →
    ∀ n ≥ n₀, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ β ≤ β₀, (weakUps β X B (Icc 0 1) : ℝ) ≤ R X

/-- Block A. The first half of `Budget`, with one `M` for all densities of bounded energy. -/
def LeastUnif : Prop := ∀ L δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧ ∀ g, H1Density g →
  (∫ x in (0:ℝ)..1, deriv g x ^ 2) ≤ L → ∀ n : ℕ, 1 ≤ n →
    (GeneralPilot.sampleLaw g n).real {X | ¬ (n:ℝ)*oracleLoss g X ≤ M*cube n} ≤ δ

/-- The partition with the knots moved by S. -/
def moveBins (S : ℝ → ℝ) (B : Bins) : Bins := B.image fun b => (S b.1, S b.2)

/-- Block B. Step 1 of A1, and the shift of the gap in Step 3. -/
def TransportGoal : Prop := ∀ φ, Smooth01 φ → ∀ ϑ : ℝ, 0 < ϑ → ∃ σ : ℝ, 0 < σ ∧
  ∀ g, Smooth01 g → C1Near φ g σ → ∃ S : ℝ → ℝ, Measurable S ∧ StrictMonoOn S (Icc 0 1) ∧
    ContDiffOn ℝ 1 S (Icc 0 1) ∧ S 0 = 0 ∧ S 1 = 1 ∧
    (∀ x ∈ Icc (0:ℝ) 1, |S x - x| ≤ ϑ ∧ (∫ t in (0:ℝ)..S x, φ t) = ∫ t in (0:ℝ)..x, g t) ∧
    ∀ n : ℕ, (GeneralPilot.sampleLaw g n).map (fun X i => S (X i)) = GeneralPilot.sampleLaw φ n ∧
      ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ioo (0:ℝ) 1) →
        |oracleLoss φ (fun i => S (X i)) - oracleLoss g X| ≤ ϑ * oracleLoss g X ∧
        ∀ B, FreePartition B → FreePartition (moveBins S B) ∧
          |histLoss φ (fun i => S (X i)) (moveBins S B) - histLoss g X B| ≤ ϑ * histLoss g X B ∧
          occupied (fun i => S (X i)) (moveBins S B) = occupied X B ∧
          (∀ k, sizeCount (fun i => S (X i)) (moveBins S B) k = sizeCount X B k) ∧
          ∀ b ∈ B, ∀ x ∈ Ico b.1 b.2,
            |gap (fun i => S (X i)) (moveBins S B) (S x) - gap X B x| ≤
              ϑ * (n * sampleMass X b.1 b.2) * (b.2 - b.1)

/-- Block C. Proposition A1, with explicit constants in place of a sequence. -/
def UnitUnif : Prop := ∀ φ, Smooth01 φ → ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ K : ℕ,
  ∃ d e σ : ℝ, ∃ N₀ : ℕ, 0 < d ∧ d ≤ 1/4 ∧ 0 < e ∧ 0 < σ ∧
    ∀ g, Smooth01 g → C1Near φ g σ → ∀ N ≥ N₀, ∃ E : Set (Fin N → ℝ), MeasurableSet E ∧
      (GeneralPilot.sampleLaw g N).real Eᶜ ≤ δ ∧ ∀ X ∈ E, ∀ B, UnitNear g X d e B → UnitLaw g ε K X B

end OracleCount.LineCount
