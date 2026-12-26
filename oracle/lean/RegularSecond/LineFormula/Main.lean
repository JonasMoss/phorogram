module

public import RegularSecond.LineFormula.MidList
public import RegularSecond.LineFormula.Menu
public import RegularSecond.LineGap.Mesh

/-! # The formula for the value of hindsight on ℝ and [0,∞) -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineH1
open LineFormula Upper Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- The gain is at most the shortfall of the noise, also after a move of the origin to [0,h). -/
theorem gain_le {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h) (a : ℝ) (X : Fin n → ℝ) :
    risk f n h a - loss f h a X ≤ 1 / (n * h) - noise f h (a - ⌊a / h⌋ * h) X := by
  have hw := weak hΩ hf
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set a' := a - ⌊a / h⌋ * h with ha
  have e1 (X : Fin n → ℝ) : loss f h a X = loss f h a' X := (LineGap.loss_shift f hh a _ X).symm
  have e2 : risk f n h a = risk f n h a' := integral_congr_ae (.of_forall e1)
  rw [e1, e2, loss_eq hh hw.sq, risk_bias hΩ hf hh hn]
  have h1 : 0 ≤ ((∫ x, f x ^ 2) - bias f h a') / n :=
    div_nonneg (sub_nonneg.mpr (bias_le_sq' hh hw.sq)) hn'.le
  have e3 : 1 / h / n = 1 / (n * h) := by field_simp
  rw [e3]; linarith

/-- **Upper bounds near m₀ under the log-moment.** -/
theorem near_moment (hm : LogMoment f (1/4)) {𝒢 : Set (ℝ × ℝ)} (h𝒢 : ∀ G ∈ 𝒢, 0 < G.1) :
    NearUpper 𝒢 f f' := by
  obtain ⟨C, hC, K, hK, h1⟩ := mid_crude hΩ hf
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨ω, hω, hω1, R₁, h2⟩ := mid_list hΩ hf hε
  obtain ⟨R, hR, h3⟩ := far_xi hΩ hf hm hε R₁
  refine ⟨K, hK, ω, hω, ?_⟩
  filter_upwards [h1 R, h2 R hR, h3, scale_facts hΩ hf 1] with n h1 h2 ⟨ξ, x1, x2, x3, x4⟩ ⟨hn, hb1, _⟩
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have win {h : ℝ} (hw : |1 / h - b| ≤ ω * b) : 1 / h ≤ 2 * b ∧ b ≤ 2 * (1 / h) := by
    have w1 : ω * b ≤ 1 / 4 * b := by gcongr
    have w2 := abs_le.mp (hw.trans w1)
    constructor <;> linarith [w2.1, w2.2]
  have main {G : ℝ × ℝ} (hG : 0 < G.1) (hw : |1 / G.1 - b| ≤ ω * b) (X : Fin n → ℝ) :
      risk f n G.1 G.2 - loss f G.1 G.2 X ≤ (∑ i ∈ mid R, ∫ x in piece i,
        dens f G.1 (G.2 - ⌊G.2 / G.1⌋ * G.1) X x) + ξ X :=
    (gain_le hΩ hf hn hG G.2 X).trans (x4 X G.1 _ hG (win hw).1 (win hw).2)
  refine ⟨ξ, x1, x2, x3, (measure_mono ?_).trans h1, fun S hS 𝒜 h𝒜 hA => ?_⟩
  · rintro X ⟨G, hG, hw, hX⟩
    exact ⟨G.1, _, h𝒢 G hG, (win hw).1, (win hw).2, by linarith [main (h𝒢 G hG) hw X]⟩
  · refine (measure_mono ?_).trans (h2 S hS ((fun G : ℝ × ℝ => (G.1, G.2 - ⌊G.2 / G.1⌋ * G.1)) '' 𝒜) ?_)
    · rintro X ⟨G, hG, hX⟩
      exact ⟨_, mem_image_of_mem _ hG, by linarith [main (h𝒢 G (h𝒜 hG)) (hA G hG).1 X]⟩
    · rintro _ ⟨G, hG, rfl⟩
      have hh := h𝒢 G (h𝒜 hG)
      have e1 := Int.floor_le (G.2 / G.1); have e2 := Int.lt_floor_add_one (G.2 / G.1)
      rw [le_div_iff₀ hh] at e1
      rw [div_lt_iff₀ hh] at e2
      exact ⟨⟨hh, (hA G hG).1⟩, by dsimp only; linarith, by dsimp only; linarith, (hA G hG).2⟩

end LineH1

/-- **Goal 7**: the value of hindsight on ℝ and on [0,∞). -/
theorem formula_line : FormulaLine := by
  intro Ω hΩ f f' hf 𝒢 h𝒢
  refine ⟨fun n _ => LineH1.integrable_best hΩ hf h𝒢 n,
    (LineH1.value_facts hΩ hf h𝒢 one_pos).mono fun _ h => h.1, LineH1.lower_mean hΩ hf h𝒢, fun h => ?_⟩
  refine LineH1.formula_of_near hΩ hf h𝒢 ?_
  rcases h with h | rfl
  · exact LineH1.near_moment hΩ hf h fun G hG => (fits_of_mem h𝒢 hG).1
  · exact LineH1.near_menu hΩ hf

end OracleCount.RegularSecond
