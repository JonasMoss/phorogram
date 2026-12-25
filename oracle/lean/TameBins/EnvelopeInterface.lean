module

public import CountClt.Envelope

/-!
# The number of bins in a window, for problems of every length

`envelope_at` in `CountClt/Envelope.lean` bounds the counts of all problems on subintervals [a,c) of
a window [x,z), if c-a is at least a fixed number of units n^{-1/3}. Here is the statement without
this condition. It holds for all partitions whose cost is within a fixed number ε of the least one
(`EnvelopeNear`), so also for the limiting counts (`EnvelopeAny`). The window may have any length
too. The proof is in `EnvelopeMain.lean`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
@[expose] public section
namespace TameBins.Envelope
open OracleCount OracleCount.CLT OracleCount.GeneralPilot OracleCount.AlmostSure

/-- A partition of [a,c) whose cost, n times the loss, is within ε of the least one. -/
structure NearBest (f : ℝ → ℝ) (n : ℕ) (w : Batch) (a c ε : ℝ) (P : Bins) : Prop where
  part : PartOn a c P
  best : ∀ Q, PartOn a c Q → winCost f n w P ≤ winCost f n w Q + ε

/-- The size of the number of bins in a window of length ℓ, with n = T^3. The first term is the root
of the number of observations. It is the larger one for ℓ ≤ 1/T. The second one is the number of
units times n^{1/3}. -/
def size (T ℓ : ℝ) : ℝ := √(T^3*ℓ) + T^2*ℓ

/-- **The envelope for problems of every length.** Poisson model, with n = T^3 expected
observations. The constants M q depend on ε, on the bounds lo, hi of the density and on the bound Λ
of its slope only. For each window [x,z) in [0,1] there is one variable Y. Almost surely it bounds
the number of occupied bins of every partition of [a,c) with a cost within ε of the least one, for
all a < c in [x,z]. Its moment of order q is at most M q (nℓ + size^q), where ℓ = z-x. For q ≥ 2 the
term nℓ matters only if nℓ < 1. -/
def EnvelopeNear : Prop := ∀ lo hi Λ ε : ℝ, 0 < lo → 0 ≤ ε → ∃ M : ℕ → ℝ, ∀ (f : ℝ → ℝ),
  Bounds f lo hi Λ → Continuous f → H1Density f → ∀ (n : ℕ) (T : ℝ), 1 ≤ T → (n:ℝ) = T^3 →
    ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1 → ∃ Y : Batch → ℝ,
      Moments (poissonSample (densLaw f) n) Y (fun q => M q * (n*(z-x) + size T (z-x) ^ q)) ∧
      ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, x ≤ a → a < c → c ≤ z →
        ∀ P, NearBest f n w a c ε P → ((occ w P).card : ℝ) ≤ Y w

/-- The same for the limiting counts, the least and the greatest one included. -/
def EnvelopeAny : Prop := ∀ lo hi Λ : ℝ, 0 < lo → ∃ M : ℕ → ℝ, ∀ (f : ℝ → ℝ), Bounds f lo hi Λ →
  Continuous f → H1Density f → ∀ (n : ℕ) (T : ℝ), 1 ≤ T → (n:ℝ) = T^3 →
    ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1 → ∃ Y : Batch → ℝ,
      Moments (poissonSample (densLaw f) n) Y (fun q => M q * (n*(z-x) + size T (z-x) ^ q)) ∧
      ∀ᵐ w ∂poissonSample (densLaw f) n, ∀ a c, x ≤ a → a < c → c ≤ z →
        ∀ m ∈ winCounts f n a c w, (m:ℝ) ≤ Y w

end TameBins.Envelope
