import Survey.CountLimit
import RateLadder.Sublinear
import LineUpper.Sublinear

/-! # The number of bins in heavy tails

Theorem 8.4 of oracle/survey.md. In a heavy tail the best histogram puts bins around single observations, and no rate
below n covers all tails. `fewest` is the least number of occupied bins of a best histogram on ℝ, see
CountLimit.lean. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Survey
variable {n : ℕ} {f : ℝ → ℝ}

/-- On ℝ the least number is that of the library. -/
theorem fewest_line (hf : OracleCount.SquareDensity f) (X : Sample n) :
    fewest univ f X = OracleCount.leastCount f X := by
  have h (B : Bins) : FitIn univ X B ↔ OracleCount.LineFit X B :=
    ⟨FitIn.line, fun h => ⟨⟨h.proper, h.sep, h.covers, fun _ _ => trivial⟩, fun _ _ => trivial⟩⟩
  have e (B : Bins) (hB : OracleCount.LineFit X B) :
      excess f X B = OracleCount.lineLoss f X B - ∫ x, f x^2 := by
    rw [excess_eq hf.integrable hB, hB.loss_eq hf.integrable hf.sq]; ring
  simp only [fewest, OracleCount.leastCount, numbersNear, OracleCount.lineCounts, OracleCount.LineNear, h, occupied_eq]
  congr 1
  ext m
  refine forall₂_congr fun τ _ => exists_congr fun B => ?_
  rw [and_assoc]
  refine and_congr_right fun hB => and_congr_left fun _ => forall₂_congr fun A hA => ?_
  rw [e B hB, e A hA]
  constructor <;> intro <;> linarith

/-- **No rate below n covers all tails** (Theorem 8.4). Let r n > 0 and r n / n → 0. There is a smooth, positive, even
density f on ℝ, in H¹(ℝ) and strictly decreasing on [0,∞), for which the least number of occupied bins of a best
histogram, divided by r n, tends to infinity in probability. -/
theorem heavy_tails {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr' : Tendsto (fun n : ℕ => r n / n) atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, DensityOn univ f ∧ Class.On .sobolev univ f ∧ ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧
      (∀ x, f (-x) = f x) ∧ StrictAntiOn f (Ici 0) ∧
      ∀ M : ℝ, Tendsto (fun n => samplesOn univ f n {X | (fewest univ f X : ℝ) / r n < M}) atTop (𝓝 0) := by
  obtain ⟨L, hL, h⟩ := OracleCount.exists_density_beating hr hr'
  have hf := OracleCount.mix_nice hL
  have h1 := hf.h1.lineH1 hf.density
  refine ⟨_, ⟨fun x _ => (hf.pos x).le, by simpa using hf.density.total⟩,
    ⟨fun a _ b _ => h1.ac a b, hf.density.sq.integrableOn, h1.deriv_sq.integrableOn⟩, hf.smooth, hf.pos, hf.even,
    hf.anti, fun M => ?_⟩
  simpa only [line_samples, fewest_line hf.density, div_lt_iff₀ (hr _)] using h M

end Survey
