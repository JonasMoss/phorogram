module

public import FixedBin.WidthRates
public import FixedBin.BrownianTest
import FixedBin.Interior
import Mathlib.Tactic

/-! # Moving between the original fit and the local comparison

See oracle/note/fixed-bin/README.md, “Two rates in Lean”. An interior
fit suffices off an event of vanishing probability. The test envelope on
a finite window only sees the path inside that window. -/

open MeasureTheory Filter Topology Set BoundedContinuousFunction
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin
open HistogramAIC.Linear (law W W_meas)

structure InteriorFits (T : Sequence) : Prop where
  measurable : ∀ n, Measurable (T n)
  approx : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∃ U : Data n → ℝ,
    Fits U ∧ (samples n).real {x | U x ≠ T n x} ≤ ε

theorem FitsAll.interiorFits {T : Sequence} (h : FitsAll T) : InteriorFits T where
  measurable := h.measurable
  approx ε he := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ⟨T n,h.fits n hn,by simp [he.le]⟩

theorem FitsWidths.interiorFits {T : Sequence} {w : ℕ → ℝ} (h : FitsWidths w T)
    (hw : Widths w) : InteriorFits T where
  measurable := h.measurable
  approx ε he := by
    filter_upwards [eventually_ge_atTop 1,
      hw.vanishes.eventually_lt_const (by norm_num : (0:ℝ) < 1/10),
      interior hw he] with n hn hc hi
    obtain ⟨U,hU,ha⟩ := fallback hn hc.le (h.fits n hn)
    refine ⟨U,hU,(measureReal_mono ?_).trans (hi _ (h.fits n hn))⟩
    exact fun x hx hcut => hx (ha x hcut)

theorem window_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ → ℝ} {R : ℝ} (hy : Measurable Y)
    (hlaw : μ.map Y = law.map (fun p u => W p (max (-R) (min u R))))
    (s : ℝ) (g : ℝ × ℝ × ℝ →ᵇ ℝ) (δ : ℝ) :
    (∫ ω, upperTest s g R δ (Y ω) ∂μ) = ∫ p, upperTest s g R δ (W p) ∂law := by
  have hm := measurable_upperTest s g R δ
  have hW : Measurable (fun p u => W p (max (-R) (min u R))) :=
    Measurable.of_eval fun _ => W_meas _
  rw [← integral_map hy.aemeasurable hm.aestronglyMeasurable, hlaw,
    integral_map hW.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with p
  apply envelope_congr
  intro u hu
  obtain ⟨hl,hr⟩ := abs_le.mp hu.le
  simp only [objective, min_eq_left hr, max_eq_right hl]

end OracleCount.FixedBin
