module
public import HaarRisk.CartCut
public import HaarRisk.CartAverage
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
import Mathlib.Tactic

/-! # Middle-half CART on a block of length 2 ∛6

Use the bridge on [1/4,3/4] conditional on its endpoints. In units of
twice the bridge the endpoints are a+d, a-d. The interior is parametrised
by t = 2(p-1/4)/(3/4-p). We integrate in the endpoint mean a and the
driving Brownian motion W. The estimate is uniform in d.
-/

noncomputable section
@[expose] public section
namespace OracleCount.Cart
open Real MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

def frac (t : ℝ≥0) : ℝ := 1/4+(t:ℝ)/(2*(2+t))

theorem frac_bounds (t : ℝ≥0) : 1/4 ≤ frac t ∧ frac t ≤ 3/4 := by
  unfold frac
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith

def bridge (W : ℝ≥0 → Ω → ℝ) (a d : ℝ) (t : ℝ≥0) (ω : Ω) :=
  (a+d+(a-d)*(t:ℝ)/2+W t ω)/(1+(t:ℝ)/2)

/-- The returned scale and noise must beat every competitor. This only uses
the lower bound on the winning score, so includes both endpoints and ties. -/
structure Wins (W : ℝ≥0 → Ω → ℝ) (a d : ℝ) (ω : Ω) (s z : ℝ) : Prop where
  lo : 0.866 ≤ s
  hi : s ≤ 1
  best : ∀ t : ℝ≥0, (√3 * scale (frac t) + bridge W a d t ω / scale (frac t))^2 ≤
    (√3*s+z)^2

theorem Wins.cost {a d s z u : ℝ} {t : ℝ≥0} {ω : Ω}
    (h : Wins W a d ω s z) (hu : u ∈ Ioc (0:ℝ) 3)
    (ht : √(u+1/6) ≤ bridge W a d t ω) : u ≤ remainder s z := by
  obtain ⟨hl,hr⟩ := scale_bounds (frac_bounds t).1 (frac_bounds t).2
  exact charge h.lo h.hi hu.1.le hu.2
    ((pow_le_pow_left₀ (by positivity) (barrier hl hr hu.1.le ht) 2).trans (h.best t))

/-- A bridge crossing is a first passage of Brownian motion with linear drift.
No independence between the winning location and the bridge is assumed. -/
theorem crossing (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (x a d : ℝ) {E : Set Ω} (h : ∀ᵐ ω ∂P, ∀ t, x ≤ bridge W a d t ω → ω ∈ E) :
    exp (-(x-a)^2) ≤ P.real E := by
  by_cases ha : x ≤ a+d
  · have he : E =ᵐ[P] univ := by
      filter_upwards [h] with ω hw
      exact iff_true_intro (hw 0 (by simpa [bridge,h0] using ha))
    rw [measureReal_congr he,probReal_univ]
    exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x-a)])
  let μ := (a-d-x)/2
  let b := x-(a+d)
  have hb : 0 < b := sub_pos.mpr (not_le.mp ha)
  let X := driftedBrownian μ 1 W
  have hcx : ∀ ω, Continuous (X · ω) := fun ω => continuous_driftedBrownian μ 1 (hc ω)
  have hm : Measurable (levelPassageTime X b) := measurable_levelPassageTime
    (measurable_driftedBrownian μ 1 (fun t => (hW.adapted t).mono (ℱ.le t) le_rfl)) hcx b
  have he := hW.integral_indicator_exp_neg_mul_levelPassageTime_driftedBrownian
    hc h0 μ hb (le_refl (0:ℝ))
  simp only [neg_zero, zero_mul, exp_zero, mul_zero, add_zero, sqrt_sq_eq_abs] at he
  rw [integral_indicator_const (1:ℝ) (measurableSet_lt hm measurable_const),
    smul_eq_mul, mul_one] at he
  refine le_trans (b := exp (b*(μ-|μ|))) ?_ ?_
  · rw [exp_le_exp]
    rcases le_total 0 μ with hm' | hm'
    · rw [abs_of_nonneg hm', sub_self,mul_zero]
      exact neg_nonpos.mpr (sq_nonneg _)
    rw [abs_of_nonpos hm']
    unfold b μ
    nlinarith [sq_nonneg d]
  rw [← he]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hw hω
  have hp := (levelPassageTime_spec_of_lt_top (hcx ω)
    (show X 0 ω ≤ b by simpa [X,h0] using hb.le) hω).1
  apply hw ((levelPassageTime X b ω).untopD 0)
  rw [bridge, le_div_iff₀ (by positivity)]
  rw [show X = driftedBrownian μ 1 W by rfl, driftedBrownian_apply] at hp
  unfold μ b at hp
  unfold X μ b
  linarith

/-- After perfect pruning, even the remainder above root noise plus
one unit of bias exceeds one in expectation. A fixed midpoint costs one. -/
theorem middle_half (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    (d : ℝ) (s z : ℝ × Ω → ℝ) (hs : Measurable s) (hz : Measurable z)
    (hb : ∀ v, 0.866 ≤ s v ∧ s v ≤ 1)
    (hw : ∀ a, ∀ᵐ ω ∂P, Wins W a d ω (s (a,ω)) (z (a,ω))) :
    1.006 < ∫ v, remainder (s v) (z v) ∂centerLaw.prod P := by
  refine layer (by unfold remainder; fun_prop) (fun ⟨a,ω⟩ =>
    remainder_range (hb (a,ω)).1 (hb (a,ω)).2) ?_
  intro u hu a
  refine crossing hW hc h0 _ a d ?_
  filter_upwards [hw a] with ω h t ht
  exact h.cost hu ht

end OracleCount.Cart
