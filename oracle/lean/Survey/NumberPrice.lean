import Survey.Counts
import NumberPrice.Main

/-! # A number of bins is a price per bin

Theorem 5.3 of oracle/survey.md. For every k the sample places the cuts of a histogram with k bins of width at least
w, and w is of order n^(-1/3). Then the best fit with k bins and the best fit at a price per bin are the same thing in
the limit. The definitions of fits are in `Survey/Counts.lean`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {f : ℝ → ℝ} {c : ℝ}

/-- The least widths satisfy n^(1/3) w → c. For every k ≤ 1/w there is a fit with k bins, whose score is within τ ≥ 0 of
the least, and n w τ → 0. -/
structure NearFits (c : ℝ) (w τ : ℕ → ℝ) (d : ∀ n, Fits (w n) n) : Prop where
  width : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c)
  nonneg : ∀ n, 0 ≤ τ n
  small : Tendsto (fun n : ℕ => n * w n * τ n) atTop (𝓝 0)
  fit : ∀ n k, Fit (w n) (τ n) (d n k)

/-- p is a price of z: if k w → z, then the mean loss of the fit with k bins is D(p)/(n w) to first order. The
numbers k do not depend on the sample. If w n > 1 there is no number of bins for this n, and no such k. Only large n
matter for the limit, so w can be made smaller there. -/
def IsPrice (f : ℝ → ℝ) (c : ℝ) (D : ℝ → ℝ) (z p : ℝ) : Prop :=
  ∀ w τ d, NearFits c w τ d → ∀ k : ∀ n, Numbers (w n), Tendsto (fun n => k n * w n) atTop (𝓝 z) →
    Tendsto (fun n : ℕ => n * w n * ∫ X, loss f (fitted (d n (k n)) X) ∂samples f n) atTop (𝓝 (D p))

/-- **A number is a price.** Let f be a positive density with a continuous derivative that is not uniform, and c > 0.
There is a function D, which depends on f and c only, such that

* every z in (0,1) has a price,
* every real p is the price of some z in (0,1], so the first part says what D(p) is, for p = 0 too. Let p ≠ 0, and let K
  minimize the score plus p/n per bin. Then K w tends to z in probability, and the mean loss at K is D(p)/(n w) to first
  order,
* the mean of the least loss over k is inf D/(n w) to first order. -/
theorem number_price (hf : Density f) (hc : ContDiffOn ℝ 1 f (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hu : NotUniform f) (h0 : 0 < c) :
    ∃ D : ℝ → ℝ,
      (∀ z, 0 < z → z < 1 → ∃ p, IsPrice f c D z p) ∧
      (∀ p, ∃ z, 0 < z ∧ z ≤ 1 ∧ IsPrice f c D z p ∧ (p ≠ 0 →
        ∀ w τ d, NearFits c w τ d → ∀ K : ∀ n, Sample n → Numbers (w n),
          (∀ n, Minimizes (fun k X => score X (fitted (d n k) X) + p / n * k) (K n)) →
          (∀ r > 0, Likely f fun n X => |K n X * w n - z| ≤ r) ∧
          Tendsto (fun n : ℕ => n * w n * ∫ X, loss f (fitted (d n (K n X)) X) ∂samples f n) atTop (𝓝 (D p)))) ∧
      ∀ w τ d, NearFits c w τ d →
        Tendsto (fun n : ℕ => n * w n * ∫ X, hindsight f (d n) X ∂samples f n) atTop (𝓝 (⨅ p, D p)) := by
  have hF : OracleCount.FactorFour.Density f := ⟨hc, hpos, hf.mass⟩
  have set {w τ d} (h : NearFits c w τ d) : OracleCount.NumberPrice.Setting f c w τ d :=
    ⟨hF, hu, h0, h.width, h.nonneg, h.small, fun n => fits_iff.mp (h.fit n)⟩
  have price {z p} (z0 : 0 < z) (z1 : z ≤ 1) (hp : OracleCount.NumberPrice.PriceFor f c z p) :
      IsPrice f c (OracleCount.NumberPrice.priceLoss f c) z p := fun w τ d h k hk => by
    simp only [loss_fitted, samples_eq]
    exact (OracleCount.NumberPrice.number_is_price (set h) z0 z1 hp hk).1
  refine ⟨OracleCount.NumberPrice.priceLoss f c, fun z z0 z1 => ?_, fun p => ?_, fun w τ d h => ?_⟩
  · obtain ⟨p, hp⟩ := (OracleCount.NumberPrice.prices hF hu h0).1 z z0 z1
    exact ⟨p, price z0 z1.le hp⟩
  · by_cases hp : p = 0
    · obtain ⟨z, z0, z1, hz⟩ := (OracleCount.NumberPrice.prices hF hu h0).2 p
      exact ⟨z, z0, z1, price z0 z1 hz, fun h => absurd hp h⟩
    obtain ⟨-, h2, h3, h4⟩ := OracleCount.NumberPrice.rate_facts hF hu h0 hp
    refine ⟨_, h2, h3, price h2 h3 h4, fun _ w τ d h K hK => ?_⟩
    have h5 (n) : OracleCount.CountCurve.PricedChoice p (d n) (K n) := ⟨(hK n).meas, fun X k => by
      have := (hK n).best X k
      simp only [fitted, score_hist, div_mul_eq_mul_div] at this
      exact this⟩
    obtain ⟨h6, h7, -⟩ := OracleCount.NumberPrice.price_is_number (set h) hp h5
    refine ⟨fun r hr => ?_, ?_⟩
    · have hP (n) := OracleCount.GeneralPilot.sampleLaw_prob hf.h1 n
      simp only [Likely, samples_eq, not_le]
      exact (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) ENNReal.zero_ne_top).mp (h6 r hr)
    · simp only [loss_fitted, samples_eq]; exact h7
  · simp only [hindsight_eq, samples_eq]
    exact (OracleCount.NumberPrice.hindsight_price (set h)).1

end Survey
