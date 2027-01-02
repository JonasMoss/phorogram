module

public import RegularSecond.Gap.Final

/-! # What the gap folder offers

* `gap_unit : GapUnit`, and `second_rare`, the same for one density.
* `gap_tendsto`: the best number of bins is ahead by more than $\theta_n$ with probability tending
  to 1, whenever $\theta_n=o(\sqrt{m_0}/(n\sqrt{\log n}))$.
* `second_close`: both the best and the second best number of bins are near m₀.
* `gap_forms`: the finite dimensional lemma, for any quadratic Gaussian forms and any means.
* `quadJ_gap`, `var_facts`: no two losses near m₀ are close in variance. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap

variable {f f' : ℝ → ℝ}

theorem gap_tendsto (hf : UnitH1 f f') {θ : ℕ → ℝ}
    (hθ : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, θ n ≤ ε * gapScale f' n) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m k, Second f (θ n) X m k}) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := second_rare hf
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, hr, hrε⟩ : ∃ r > (0:ℝ), ENNReal.ofReal (C * r) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · have h0 := ENNReal.toReal_pos hε.ne' hne
      refine ⟨ε.toReal / C, by positivity, ?_⟩
      rw [mul_div_cancel₀ _ hC.ne', ENNReal.ofReal_toReal hne]
  filter_upwards [h r hr, hθ r hr] with n h1 h2
  refine (measure_mono fun X hX => ?_).trans (h1.trans hrε)
  obtain ⟨m, k, a1, a2, a3, a4, a5⟩ := hX
  exact ⟨m, k, a1, a2, a3, a4, by linarith⟩

end OracleCount.RegularSecond.Gap
