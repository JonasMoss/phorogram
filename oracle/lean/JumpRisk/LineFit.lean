module

public import JumpRisk.Fit
public import JumpRisk.LineRule
public import JumpRisk.Line.Density
public import LineRisk.Knots

/-! # One histogram rule on the line and on the half-line

`knot_sharp`: near fits with knots in a set S, fitted to an estimate with risk o(n^{-2/3}), have the
limit of the oracle risk. With S = ℝ this is the line. With S = [0,∞) it is the half-line, since a
density on [0,∞) is a density of bounded variation on ℝ with a jump at 0. The estimate need not
vanish on the negative side: its integral there adds the same constant to the loss of every fit.
`lineOneRule_of` and `halfOneRule_of` use the same estimate. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open LineRisk HalfRisk
variable {f : ℝ → ℝ} {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {τ : ℕ → ℝ} {S : Set ℝ}
  {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}

/-- **Near fits with knots in S have the oracle's limit.** The estimate may use the same sample as
the histogram. -/
theorem knot_sharp (h : SquareDensity f) (hq : LinePilotRisk f q) (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    (hB : ∀ n, ∀ᵐ X ∂sampleLaw n (tailLaw f), LineKnotFit (q n X) X S (τ n) (B n X))
    (hm : ∀ n, Measurable fun X => lineLoss f X (B n X)) {ℓ : ℝ}
    (ho : ∀ n : ℕ, 1 ≤ n → Integrable (fun X => lineKnotLoss f X S) (sampleLaw n (tailLaw f)))
    (hℓ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineKnotLoss f X S ∂sampleLaw n (tailLaw f))
      atTop (𝓝 ℓ)) :
    (∀ᶠ n in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
        atTop (𝓝 ℓ) := by
  have := h.prob
  refine excess_limit (fun n X => lineLoss_nonneg _ _ _) hm ho hq.int hq.lim hτ (fun n => ?_) hℓ
  filter_upwards [hB n] with X hX
  exact ⟨lineKnotLoss_le f hX.1 hX.2.1, fun η hη => GeneralPilot.gap_le (lineLoss_nonneg _ _ _)
    (Real.iInf_nonneg fun _ => lineLoss_nonneg _ _ _)
    (add_nonneg (mul_nonneg zero_le_two (lineDist_nonneg (q n X) f)) (h0 n)) hη
    (hX.attain (h0 n) h.memLp (hq.l2 n X) le_rfl)⟩

namespace LinePilot
variable {n : ℕ} {p : (Fin n → ℝ) → ℝ → ℝ}

theorem sq_meas (hp : LinePilot p) : Measurable fun X => ∫ x, p X x ^ 2 :=
  (hp.meas.pow_const 2).stronglyMeasurable.integral_prod_right.measurable

theorem mass_meas (hp : LinePilot p) (l r : ℝ) : Measurable fun X => ∫ x in Ico l r, p X x :=
  hp.meas.stronglyMeasurable.integral_prod_right.measurable

end LinePilot

/-! ### The line -/

/-- **One rule on the line.** -/
theorem lineOneRule_of (h1 : LineOracleLimit) (h2 : LineOnePilot) : LineOneRule := by
  obtain ⟨q, hq, hr⟩ := h2
  choose B hB hm using fun n => exists_measurable_fit (hq n).int
    (fun X => ((hq n).memLp X).integrable_sq) (hq n).sq_meas (hq n).mass_meas
    (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))
  refine ⟨B, fun n X => (hB n X).1, fun f h => ?_⟩
  obtain ⟨-, ho, hl⟩ := h1 f h
  obtain ⟨M, v, V, hv⟩ := OnLine.of_line h
  simp only [funext (OnLine.oracle_eq_knot f)] at ho hl
  exact knot_sharp hv.density (hr f h) (fun n => by positivity) tol_lim
    (fun n => ae_of_all _ fun X => ⟨(hB n X).1, fun _ _ => ⟨mem_univ _, mem_univ _⟩,
      fun C hC _ => (hB n X).2 C hC⟩)
    (fun n => hm n f hv.int hv.sq) ho hl

/-! ### The half-line -/

/-- Set to zero on the negative side, a density on the half-line is one on the line. -/
theorem HalfBV.line (h : HalfBV f) : LineBV (HalfRisk.cut f) := by
  obtain ⟨M, v, V, hv⟩ := OnLine.of_half h
  exact ⟨bv_of_var ((hv.mono.monotoneOn _).boundedVariationOn fun x _ => hv.bdd x)
    fun x _ y _ => hv.var x y, hv.nonneg, hv.total⟩

/-- **One rule on the half-line**, from the estimate for the line. -/
theorem halfOneRule_of (h1 : HalfOracleLimit) (h2 : LineOnePilot) : HalfOneRule := by
  obtain ⟨q, hq, hr⟩ := h2
  choose B hB0 hB hm using fun n => exists_measurable_half (hq n).int
    (fun X => ((hq n).memLp X).integrable_sq) (hq n).sq_meas (hq n).mass_meas
    (by positivity : (0:ℝ) < 1 / ((n:ℝ) + 1))
  refine ⟨B, fun n X hX => (hB n X hX).1, fun f h => ?_⟩
  obtain ⟨-, ho, hl⟩ := h1 f h
  obtain ⟨M, v, V, hv⟩ := OnLine.of_half h
  have hp := hv.density.prob
  have hpos := OnLine.half_nonneg (f := f) (halfLaw_eq f ▸ hp)
  simp only [fun n X => halfLoss_cut f X (hB0 n X), halfLaw_eq] at ho hl hpos ⊢
  simp only [funext (halfOracle_eq f)] at ho hl
  refine knot_sharp hv.density (hr _ h.line) (fun n => by positivity) tol_lim (fun n => ?_)
    (fun n => hm n _ hv.int hv.sq) ho hl
  filter_upwards [hpos n] with X hX
  obtain ⟨h3, h4⟩ := hB n X hX
  exact ⟨h3.1, (halfFit_iff.mp h3).2, fun C hC hS => h4 C (halfFit_iff.mpr ⟨hC, hS⟩)⟩

end OracleCount.JumpRisk
