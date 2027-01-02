module

public import RegularSecond.Aggregate.Core

/-! # The empirical spline ensemble on anchored grids -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

/-- Projection CV from the mean diagonal and the empirical average of the fit.
The normalizing softmax denominator is common to every candidate. -/
def cvWeight {n : ℕ} (k : ℝ → ℝ → ℝ) (X : Fin n → ℝ) : ℝ :=
  let tr := (∑ i, k (X i) (X i)) / n
  let sq := (∑ i, linePilot k X (X i)) / n
  let cv := (2 * tr - (n + 1 : ℝ) * sq) / (n - 1 : ℝ)
  exp (-(n * cv + 2 * min tr (2 * (n : ℝ) ^ (1/4 : ℝ))) / 4)

abbrev Kernels (ι : Type) := ι → ℕ → ℝ → ℝ → ℝ

def empiricalLine {ι : Type} (s : Finset ι) (K : Kernels ι) : Score :=
  mix s (fun i n => lineCrit (K i n)) (fun n X i => cvWeight (K i n) X)

/-- Reduction to the project's single-spline theorem. This is the plain criterion,
so the tail alternative is required even though CV enters the weights. -/
theorem empiricalLine_exact (single : ExactChoiceLine)
    {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) {f f' : ℝ → ℝ}
    (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f') (ht : Integrable f' ∨ LogMoment f (1/2))
    {ι : Type} {s : Finset ι} (hne : s.Nonempty) (K : Kernels ι)
    (hk : ∀ i ∈ s, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      SplineKernel Ω (c * (n:ℝ) ^ (-(1/4) : ℝ)) (K i n)) :
    Exact f (empiricalLine s K) := by
  apply exact_mix
  · obtain ⟨a, ha⟩ := hne
    exact fun n X => ⟨fun i _ => (exp_pos _).le, a, ha, exp_pos _⟩
  · intro i hi
    obtain ⟨c, hc, hK⟩ := hk i hi
    exact ((single Ω hΩ).2 f f' c (K i) hf hs hc hK).2 ht

end OracleCount.RegularSecond.Aggregate
