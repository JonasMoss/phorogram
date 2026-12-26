module

public import RegularSecond.Variance.Family

/-! # Least-loss variance and concentration on the line and half-line -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
open Influence

variable {f v : ℝ → ℝ} {Ω : Set ℝ} {G : ℕ → Set (ℝ × ℝ)} {𝒢 : Set (ℝ × ℝ)}

namespace LineH1
variable (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
include hΩ hf

theorem affordable (hg : 𝒢 ∈ lineFamilies Ω) : Affordable f (lineCount v) (fun _ => 𝒢) := by
  refine ⟨2,two_pos,?_⟩
  filter_upwards [best_two hΩ hf hg] with n hn
  exact ⟨⟨_,nat_mem hg one_pos⟩,fun _ h => (fits_of_mem hg h).1,
    (integrable_best hΩ hf hg n).aemeasurable,hn⟩

/-- Proposition 2 with a logarithmic improvement, uniformly over search
families of the required risk order, without any log moment. -/
theorem variance_search (hg : Affordable f (lineCount v) G) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, Var[bestLoss (G n) f; sampleLaw f n] ≤
      C * lineCount v n / n^2 :=
  variance_family (weak hΩ hf) (le_bound hΩ hf) (by positivity)
    (slope_pos hΩ hf) (count_cube hΩ hf) hg

theorem best_mem (hg : Affordable f (lineCount v) G) :
    ∀ᶠ n in atTop, MemLp (bestLoss (G n) f) 2 (sampleLaw f n) := by
  obtain ⟨_,_,h⟩ := hg
  filter_upwards [h,eventually_gt_atTop 0] with n ⟨hne,hp,hme,_⟩ hn
  exact best_memLp (weak hΩ hf) hn hne hp hme

/-- The random gain concentrates about its expectation on the γ scale
even without the moment needed to bound that expectation. -/
theorem centered_search (hg : Affordable f (lineCount v) G) :
    Tendsto (fun n : ℕ => ∫ X, (lineGain (G n) f v X -
      gain (G n) f n / lineScale f v n)^2 ∂sampleLaw f n) atTop (𝓝 0) :=
  centered_mse (L := fun n => bestLoss (G n) f) (R := fun n => bestRisk (G n) f n)
    (γ := lineScale f v) (sq_pos hf) (count_tendsto hΩ hf) (fun _ => rfl)
    (best_mem hΩ hf hg) (variance_search hΩ hf hg)

end LineH1

/-- Anchored integer grids and continuous fixed origins on either domain,
as well as free origins on the line. -/
theorem variance_line (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hg : 𝒢 ∈ lineFamilies Ω) :
    (∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, Var[bestLoss 𝒢 f; sampleLaw f n] ≤
      C * lineCount v n / n^2) ∧
    Tendsto (fun n : ℕ => ∫ X, (lineGain 𝒢 f v X -
      gain 𝒢 f n / lineScale f v n)^2 ∂sampleLaw f n) atTop (𝓝 0) :=
  ⟨hf.variance_search hΩ (hf.affordable hΩ hg),hf.centered_search hΩ (hf.affordable hΩ hg)⟩

end OracleCount.RegularSecond
