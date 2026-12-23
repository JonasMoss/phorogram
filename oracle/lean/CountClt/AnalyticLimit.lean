module

public import CountClt.AnalyticClass
public import CountClt.PeakLimit
import Mathlib.Tactic

/-! # The number of bins for analytic densities

Section 4 of `oracle/notes/clt-class-lean.md`. Let f be a positive density on [0,1] that is analytic
on a neighbourhood of [0,1] and not uniform on [0,1]. Then the least and the greatest optimal number
of bins have a variance of the exact order n and a normal limit (`count_normal_analytic`). The
variance divided by n converges to the constant v of all densities with smooth pieces and critical
points (`count_clt_analytic`). There is no condition on the zeros of f'. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

/-- **The normal limit for analytic densities.** This is `count_normal_bumpy` for analytic
densities. The count is divided by its own standard deviation. -/
theorem count_normal_analytic {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Icc 0 1))
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hmass : (∫ x in (0:ℝ)..1, f x) = 1)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hc : IsExtreme count) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    ∀ x : ℝ, Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  have hb := bumpy_of_analytic hf hpos hmass hne
  have : Fact (Bumpy f) := ⟨hb⟩
  exact ⟨(count_normal_bumpy hc).1, count_normal_bumpy_cdf hb hc⟩

/-- **One constant for analytic densities.** There is one number v > 0 with the following two
properties. For every density of the class `PeakSmooth` the variance of the number of bins, divided
by n, converges to v. This class contains the densities of `count_clt_normal` and of
`count_clt_smooth`, so v is the number of these theorems. Let f be a positive density that is
analytic on a neighbourhood of [0,1] and not uniform on [0,1]. Let m be the least or the greatest
optimal number of bins of a sample of size n. Then the variance of m divided by n converges to v,
and m, centred at its mean and divided by √(v n), is normal in the limit. -/
theorem count_clt_analytic : ∃ v : ℝ, 0 < v ∧
    (∀ f : ℝ → ℝ, PeakSmooth f →
      ∀ m : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (m = fun _ => loCount f) ∨ (m = fun _ => hiCount f) →
        Tendsto (fun n : ℕ => Var[m n; sampleLaw f n]/n) atTop (𝓝 v)) ∧
    ∀ f : ℝ → ℝ, AnalyticOnNhd ℝ f (Icc 0 1) → (∀ x ∈ Icc (0:ℝ) 1, 0 < f x) →
      (∫ x in (0:ℝ)..1, f x) = 1 → (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) →
      ∀ m : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (m = fun _ => loCount f) ∨ (m = fun _ => hiCount f) →
        Tendsto (fun n : ℕ => Var[m n; sampleLaw f n]/n) atTop (𝓝 v) ∧
        ∀ x : ℝ, Tendsto (fun n : ℕ => (sampleLaw f n).real
          {X | m n X ≤ (∫ Y, m n Y ∂sampleLaw f n) + x*√(v*n)}) atTop
          (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  obtain ⟨v, hv, h⟩ := count_clt_peak
  have key (f : ℝ → ℝ) (hf : PeakSmooth f) (m : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
      (hm : (m = fun _ => loCount f) ∨ (m = fun _ => hiCount f)) :
      Tendsto (fun n : ℕ => Var[m n; sampleLaw f n]/n) atTop (𝓝 v) ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ => (sampleLaw f n).real
        {X | m n X ≤ (∫ Y, m n Y ∂sampleLaw f n) + x*√(v*n)}) atTop
        (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
    have hF : Fact (PeakSmooth f) := ⟨hf⟩
    rcases hm with rfl | rfl
    · obtain ⟨a, -, b⟩ := h f (fun f _ X => loCount f X) (.inl rfl)
      exact ⟨a, b⟩
    · obtain ⟨a, -, b⟩ := h f (fun f _ X => hiCount f X) (.inr rfl)
      exact ⟨a, b⟩
  exact ⟨v, hv, fun f hf m hm => (key f hf m hm).1, fun f hf hpos hmass hne =>
    key f (peak_of_analytic hf hpos hmass hne)⟩

end OracleCount.CLT
