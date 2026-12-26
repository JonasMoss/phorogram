module

public import RegularSecond.LineFormula.Value

/-! # What the formula worker offers on ℝ and [0,∞)

Proved for every density with `LineH1 Ω f f'`, every Ω in `lineDomains`, every allowed grid
(`Fits Ω h a`, see `fits_of_mem`) and every family in `lineFamilies Ω`, with $b_n$ = `lineCount f' n`:

* `LineH1.weak`, `LineH1.sq_pos`, `LineH1.slope_pos`, `LineH1.le_bound`: f is bounded and not flat.
* `LineH1.bias_expand`, `LineH1.bias_limit`, `LineH1.bias_lower`, `LineH1.bias_upper`: the bias,
  uniformly in the origin.
* `LineH1.risk_bias`, `LineH1.risk_smooth`, `LineH1.best_upper`, `LineH1.risk_gap`,
  `LineH1.le_risk`: the risk expansion, uniformly in the origin.
* `LineH1.level_set`, `LineH1.level_count_le`, `LineH1.level_le`, `LineH1.value_facts`,
  `LineH1.level_window`: the size of the level counts and of $\Phi_n$.
* `LineH1.count_tendsto`, `LineH1.count_cube`, `LineH1.scale_small`, `LineH1.scale_facts`.

`GainValue` follows from `formula_line` by `gainValue_of_formula`. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula

/-- $\Gamma_n/\gamma_n-\Phi_n\to0$. This is the last part of `FormulaLine`. -/
def GainValue : Prop := ∀ Ω ∈ lineDomains, ∀ f f' : ℝ → ℝ, LineH1 Ω f f' →
  ∀ 𝒢 ∈ lineFamilies Ω, LogMoment f (1/4) ∨ 𝒢 = integerGrids →
    Tendsto (fun n => gain 𝒢 f n / lineScale f f' n - lineValue 𝒢 f f' n) atTop (𝓝 0)

theorem gainValue_of_formula (H : FormulaLine) : GainValue := fun Ω hΩ f f' hf 𝒢 h𝒢 h =>
  ((H Ω hΩ f f' hf 𝒢 h𝒢).2.2.2 h).2

/-- What the value of a sequence of level counts must do for a limit point of the gain. -/
theorem GainValue.clusterPt (H : GainValue) {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) {f f' : ℝ → ℝ}
    (hf : LineH1 Ω f f') {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ lineFamilies Ω)
    (h : LogMoment f (1/4) ∨ 𝒢 = integerGrids) {c : ℝ}
    (hc : MapClusterPt c atTop fun n => lineValue 𝒢 f f' n) :
    MapClusterPt c atTop fun n => gain 𝒢 f n / lineScale f f' n := by
  have h1 := H Ω hΩ f f' hf 𝒢 h𝒢 h
  rw [mapClusterPt_iff_frequently] at hc ⊢
  intro s hs
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hs
  have h2 := Metric.tendsto_nhds.mp h1 (ε / 2) (half_pos hε)
  refine ((hc _ (Metric.ball_mem_nhds c (half_pos hε))).and_eventually h2).mono fun n ⟨h3, h4⟩ =>
    hs ?_
  rw [Metric.mem_ball, Real.dist_eq] at *
  rw [sub_zero] at h4
  have := abs_add_le (gain 𝒢 f n / lineScale f f' n - lineValue 𝒢 f f' n) (lineValue 𝒢 f f' n - c)
  rw [sub_add_sub_cancel] at this
  linarith

end OracleCount.RegularSecond.LineFormula
