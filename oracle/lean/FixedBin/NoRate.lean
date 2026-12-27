module

public import FixedBin.Events
import Mathlib.Tactic

/-! Deterministic normalization in oracle/note/fixed-bin/README.md,
“First theorem to aim for”. An error band covering most samples must
overlap each of the two bands selected with positive probability. -/

open MeasureTheory Filter Set
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

/-- The error divided by a deterministic scale is tight and bounded away
from zero in probability. -/
def TwoSided {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (E : ∀ n, Ω n → ℝ) (b : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < b n) ∧ ∀ ε > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ᶠ n in atTop, (μ n).real {ω | ¬ (c * b n ≤ E n ω ∧ E n ω ≤ C * b n)} ≤ ε

private theorem overlap {X : Type} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {A B D : X → Prop} (ha : 1/3 ≤ P.real {x | A x})
    (hb : P.real {x | ¬ B x} ≤ 1/8) (hd : P.real {x | ¬ D x} ≤ 1/8) :
    ∃ x, A x ∧ B x ∧ D x := by
  by_contra h
  have sub : {x | A x} ⊆ {x | ¬ B x} ∪ {x | ¬ D x} := by
    intro x hx
    exact or_iff_not_imp_left.mpr fun hbx hdx => h ⟨x, hx, not_not.mp hbx, hdx⟩
  have := ha.trans ((measureReal_mono sub).trans
    ((measureReal_union_le _ _).trans (add_le_add hb hd)))
  norm_num at this

/-- This applies separately to the errors of the cut and of the heights.
The selector and the errors can be dependent. -/
theorem no_rate {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (S E : ∀ n, Ω n → ℝ)
    (hw : ∀ᶠ n in atTop, 1/3 ≤ (μ n).real {ω | S n ω = first} ∧
      1/3 ≤ (μ n).real {ω | S n ω = second})
    (hb : ∀ ε > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n in atTop,
      (μ n).real {ω | ¬ (c * radius n (S n ω) ≤ E n ω ∧ E n ω ≤ C * radius n (S n ω))} ≤ ε)
    (b : ℕ → ℝ) : ¬ TwoSided μ E b := by
  intro h
  obtain ⟨c, hc, C, hC, hr⟩ := hb (1/8) (by norm_num)
  obtain ⟨a, ha, B, hB, hd⟩ := h.2 (1/8) (by norm_num)
  have hs := separation.eventually (eventually_gt_atTop (B*C / (a*c)))
  obtain ⟨n, ⟨h₁, h₂⟩, hn, hr', hd', hs'⟩ :=
    (hw.and ((eventually_ge_atTop 1).and (hr.and (hd.and hs)))).exists
  obtain ⟨x, hx, ⟨hx₁, _⟩, _, hx₂⟩ := overlap h₁ hr' hd'
  obtain ⟨y, hy, ⟨_, hy₂⟩, hy₁, _⟩ := overlap h₂ hr' hd'
  have hleft := hx₁.trans hx₂
  have hright := hy₁.trans hy₂
  simp only [hx, radius, order, ↓reduceIte] at hleft
  simp only [hy, radius, order, show second ≠ first by norm_num [first, second], ↓reduceIte] at hright
  have hstrict := (div_lt_div_iff₀ (mul_pos ha hc) (scale_pos hn 2)).mp hs'
  nlinarith only [hstrict, mul_le_mul_of_nonneg_left hleft ha.le,
    mul_le_mul_of_nonneg_left hright hB.le]

end OracleCount.FixedBin
