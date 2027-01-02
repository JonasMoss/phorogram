module

public import RegularSecond.Modulus.Menus
public import RegularSecond.Formula.Main
public import RegularSecond.LineFormula.Main
public import RegularSecond.LineFormula.Interface

/-! # The upper constants for second-order hindsight in fractional smoothness classes

For the derivative modulus O(t^α) the upper constant is √(4/3·(1−α/2)).
For H^s take α = s−1 to obtain √(2/3·(3−s)). -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Modulus

variable {f v : ℝ → ℝ} {α s : ℝ} {Ω : Set ℝ} {𝒢 : Set (ℝ × ℝ)}

private theorem upper {g φ : ℕ → ℝ} {B : ℝ}
    (h : Tendsto (fun n => g n - φ n) atTop (𝓝 0))
    (h₀ : ∀ᶠ n : ℕ in atTop, 0 ≤ φ n)
    (h₁ : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, φ n ≤ B + ε) :
    limsup g atTop ≤ B := by
  have hl : ∀ᶠ n : ℕ in atTop, -1 ≤ g n := by
    filter_upwards [h₀, h.eventually_const_le (by norm_num : (-1:ℝ) < 0)] with n hn hg
    linarith
  refine le_of_forall_pos_le_add fun ε he => limsup_le_of_le
    (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le ?_
  filter_upwards [h₁ _ (half_pos he),h.eventually_le_const (half_pos he)] with n hn hg
  linarith

/-- Expected hindsight on the unit interval under a derivative modulus. -/
theorem gain_unit (hf : UnitH1 f v) (hα : 0 < α) (hu : α ≤ 1/2)
    (hs : Shift (Icc (0:ℝ) 1) v α) :
    limsup (fun n => unitGain f n / unitScale f v n) atTop ≤ √(4/3 * (1-α/2)) :=
  upper (Formula.gain_tendsto hf) ((Formula.value_facts hf one_pos).mono fun _ h => h.2.2.1)
    (fun _ => value_unit hf hα hu hs)

/-- Expected hindsight on the two unbounded domains. The integer menu does not
require a log moment. -/
theorem gain_line (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (h𝒢 : 𝒢 ∈ lineFamilies Ω) (hm : LogMoment f (1/4) ∨ 𝒢 = integerGrids)
    (hα : 0 < α) (hu : α ≤ 1/2) (hs : Shift Ω v α) :
    limsup (fun n => gain 𝒢 f n / lineScale f v n) atTop ≤ √(4/3 * (1-α/2)) :=
  upper (LineFormula.gainValue_of_formula formula_line Ω hΩ f v hf 𝒢 h𝒢 hm)
    ((hf.value_facts hΩ h𝒢 one_pos).mono fun _ h => h.2.2.1)
    (fun _ => value_line hΩ hf h𝒢 hα hu hs)

/-- Corollary (b) in H^s on [0,1]. -/
theorem sobolev_unit (hf : UnitH1 f v) (hs : 1 < s) (hu : s ≤ 3/2)
    (hv : Fractional (Icc (0:ℝ) 1) v (s-1)) :
    limsup (fun n => unitGain f n / unitScale f v n) atTop ≤ √(2/3 * (3-s)) := by
  have h := sub_pos.mpr hs
  rw [show 2/3 * (3-s) = 4/3 * (1-(s-1)/2) by ring]
  exact gain_unit hf h (by linarith) (hv.shift measurableSet_Icc ordConnected_Icc h)

/-- The H^s constant on ℝ and [0,∞), including the anchored integer family. -/
theorem sobolev_line (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (h𝒢 : 𝒢 ∈ lineFamilies Ω) (hm : LogMoment f (1/4) ∨ 𝒢 = integerGrids)
    (hs : 1 < s) (hu : s ≤ 3/2) (hv : Fractional Ω v (s-1)) :
    limsup (fun n => gain 𝒢 f n / lineScale f v n) atTop ≤ √(2/3 * (3-s)) := by
  have h := sub_pos.mpr hs
  have hc : Ω.OrdConnected := by rcases hΩ with rfl | rfl <;> infer_instance
  rw [show 2/3 * (3-s) = 4/3 * (1-(s-1)/2) by ring]
  exact gain_line hΩ hf h𝒢 hm h (by linarith) (hv.shift (LineH1.meas_dom hΩ) hc h)

end OracleCount.RegularSecond.Modulus
