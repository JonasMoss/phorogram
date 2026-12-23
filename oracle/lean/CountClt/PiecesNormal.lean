module

public import CountClt.Normal
public import CountClt.PiecesClass
import CountClt.PiecesCutter
import Mathlib.Tactic

/-! # The normal limit for densities with kinks

The variance of the optimal number of bins has the exact order n, and the standardized count is
normal in the limit, for every density of the class `Kinked`: positive and Lipschitz, with a steep
part of a fixed fraction of the length in every interval. This includes the densities with finitely
many steep pieces, like a tent. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f : ℝ → ℝ} {count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ}

theorem Kinked.regular (h : Kinked f) (hf : Continuous f) : Regular f where
  cont := hf
  h1 := h.h1
  pos := h.pos
  lip := by obtain ⟨S, -, h1⟩ := h.lip; exact ⟨S, h1⟩

/-- The lower bound for the variance in the Poisson model. -/
theorem Kinked.variance_low (h : Kinked f) (hf : Continuous f) : VarianceLow f :=
  variance_lower_reg (h.regular hf) (h.hasCutter hf) h.not_one

/-- **The variance is at most of order n.** -/
theorem Kinked.variance_upper (h : Kinked f) (hc : IsExtreme count) :
    ∃ C : ℝ, ∀ n : ℕ, Var[count f n; sampleLaw f n] ≤ C * n := by
  obtain ⟨g, hg, hs, hl, he⟩ := h.exists_cont
  obtain ⟨C, hC⟩ := variance_upper_of (hs.regular hg) (hs.hasCutter hg) hc
  exact ⟨C, fun n => by rw [← hc.congr he n, sampleLaw, ← hl]; exact hC n⟩

/-- **The normal limit of the number of bins, for densities with kinks.** The variance of the least
and of the greatest optimal number of bins has the exact order n, and the standardized count is
normal in the limit. -/
theorem count_normal_kinked {f : ℝ → ℝ} [hF : Fact (Kinked f)] (hc : IsExtreme count) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) := by
  obtain ⟨g, hg, hs, hl, he⟩ := hF.out.exists_cont
  have := hs.h1.prob
  have h1 := count_normal_of (hs.regular hg) (hs.hasCutter hg) (hs.variance_low hg) hc
  have e : count g = count f := funext fun n => hc.congr he n
  simpa only [sampleLaw, e, hl] using h1

/-- The limit in elementary form. -/
theorem count_normal_kinked_cdf {f : ℝ → ℝ} (h : Kinked f) (hc : IsExtreme count) (x : ℝ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  obtain ⟨g, hg, hs, hl, he⟩ := h.exists_cont
  have h1 := count_normal_cdf_of (hs.regular hg) (hs.hasCutter hg) (hs.variance_low hg) hc x
  have e : count g = count f := funext fun n => hc.congr he n
  simpa only [sampleLaw, e, hl] using h1

/-- **The tent has the normal limit.** -/
theorem count_normal_tent (hc : IsExtreme count) (x : ℝ) :
    let f : ℝ → ℝ := fun x => 3/2 - 2*|x - 1/2|
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) :=
  count_normal_kinked_cdf kinked_tent hc x

end OracleCount.CLT
