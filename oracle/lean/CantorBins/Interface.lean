module

public import TameBins.GapAll
public import TameBins.NormalLimitAll

/-!
# Densities with a flat fat Cantor set: statements

The limit theorems for tame densities fail for two densities on [0,1]. Both are close to 1 and
constant on no interval, and both look flat on a closed set without interior of probability
almost 1. Proofs: `oracle/notes/cantor-lean.md`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace CantorBins
open TameBins

/-- `ConvergesTo` along the sample sizes `N 0, N 1, …`. -/
def ConvergesAlong {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (N : ℕ → ℕ) (f : ℝ → ℝ)
    (Y : ∀ n : ℕ, (Fin n → ℝ) → E) (ν : Measure E) : Prop :=
  (∀ n, AEMeasurable (Y n) (samples f n)) ∧ ∀ φ : E → ℝ, Continuous φ →
    (∃ C, ∀ z, |φ z| ≤ C * (1 + ‖z‖ ^ 2)) →
      Tendsto (fun j => ∫ X, φ (Y (N j) X) ∂samples f (N j)) atTop (𝓝 (∫ z, φ z ∂ν))

/-- The normal limit of both counts on [0,1] along the sample sizes `N j`. -/
def NormalAlong (N : ℕ → ℕ) (w : ℝ≥0) (f : ℝ → ℝ) : Prop :=
  ConvergesAlong N f (centred (least f (Icc 0 1)) f) (gaussianReal 0 w) ∧
    ConvergesAlong N f (centred (greatest f (Icc 0 1)) f) (gaussianReal 0 w)

/-- A density on [0,1] within `η` of 1. -/
structure NearOne (η : ℝ) (f : ℝ → ℝ) : Prop where
  density : Density f
  domain : IsDomain f (Icc 0 1)
  close : ∀ x ∈ Icc (0 : ℝ) 1, |f x - 1| ≤ η

/-- **The variance formula needs more than C¹.** The density is strictly increasing and has a
continuous derivative on [0,1], but `f' = 0` with probability at least `1 - η`. Along some sample
sizes the limit is the one for `f' ≠ 0`, with the full variance `v`, and the best histograms have
only one number of bins. The formula of `NormalLimit` would give at most `η v`. -/
def SlowSlope : Prop := ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ f, NearOne η f ∧
  StrictMonoOn f (Icc 0 1) ∧ ContDiffOn ℝ 1 f (Icc 0 1) ∧ slopeMass f ≤ η ∧
  ∃ N : ℕ → ℕ, StrictMono N ∧ NormalAlong N limitVar f ∧
    Tendsto (fun j => (samples f (N j)).real
      {X | least f (Icc 0 1) X = greatest f (Icc 0 1) X}) atTop (𝓝 1)

/-- The variance of a mixture of a slope, of probability `q`, and many small flat intervals. -/
def mixedVar (q : ℝ) : ℝ≥0 := limitVar * q.toNNReal + ((1 - q) * (2 - Real.pi / 2)).toNNReal

/-- **Two limits for one density.** The density of `SlowSlope` can be chosen such that along other
sample sizes `N'` it looks like a staircase with many visible steps, and the limit has another
variance. So `Var m / n` has no limit, unless `v = 2 - π/2`. -/
def TwoLimits : Prop := ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ f, NearOne η f ∧
  StrictMonoOn f (Icc 0 1) ∧ ContDiffOn ℝ 1 f (Icc 0 1) ∧ slopeMass f ≤ η ∧
  ∃ N N' : ℕ → ℕ, StrictMono N ∧ StrictMono N' ∧ NormalAlong N limitVar f ∧
    NormalAlong N' (mixedVar (slopeMass f)) f

/-- **The gap law needs more than C^∞.** The density is smooth on the whole of [0,1] and constant
on no interval, but it equals 1 on a closed set of measure at least `1 - η`. Along some sample sizes
the greatest and the least number of bins of a best histogram differ by more than any multiple of
`√n`. -/
def SmoothLargeGap : Prop := ∀ η : ℝ, 0 < η → η < 1 / 2 → ∃ f, NearOne η f ∧
  ContDiffOn ℝ ∞ f (Icc 0 1) ∧
  (∀ a b c : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∀ x ∈ Ioo a b, f x = c) ∧
  1 - η ≤ volume.real {x ∈ Icc (0 : ℝ) 1 | f x = 1} ∧
  ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (fun j => (samples f (N j)).real
    {X | (j : ℝ) * √(N j) ≤ (greatest f (Icc 0 1) X : ℝ) - least f (Icc 0 1) X}) atTop (𝓝 1)

/-! ## Shared tools -/

/-- **Best histograms are stable.** For each sample, every density close enough to `g` has only best
histograms with contents that are already best for `g`. -/
def Stable : Prop := ∀ (n : ℕ) (g : ℝ → ℝ), Density g → IsDomain g (Icc 0 1) →
  ∀ X : Fin n → ℝ, (∀ i, X i ∈ Icc (0 : ℝ) 1) → ∃ δ : ℝ, 0 < δ ∧
    ∀ f, Density f → IsDomain f (Icc 0 1) → (∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ) →
      best f (Icc 0 1) X ⊆ best g (Icc 0 1) X

/-- **Samples from close densities have close laws.** -/
def CloseLaws : Prop := ∀ (n : ℕ) (f g : ℝ → ℝ) (δ : ℝ), Density f → Density g →
  IsDomain f (Icc 0 1) → IsDomain g (Icc 0 1) → (∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ δ) →
    ∀ S, MeasurableSet S → |(samples f n).real S - (samples g n).real S| ≤ n * δ

end CantorBins
