module

public import VarLower.Final
public import TameBins.LinksUnit
import Mathlib.Tactic

/-!
# A density that is not tame

`wavy` is a positive density on [0,1] with `f'(x) = c sin (1/x)`. It is Lipschitz, so it lies in
`H¹[0,1]`. Its slope changes sign infinitely often near 0, so it is not in the class `Shape`
(`wavy_not_shape`), and the normal limit is not known for it. The lower bound applies, with
`P(f'(X) ≠ 0) = 1` (`wavy_variance`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace VarLower
open TameBins TameBins.Normal

/-- The function with the slope `sin (1/x)` and the value 2 at 0. -/
def wave0 (x : ℝ) : ℝ := 2 + ∫ t in (0:ℝ)..x, Real.sin t⁻¹

/-- The density on [0,1] that is proportional to `wave0`. -/
def wavy : ℝ → ℝ := (Icc 0 1).indicator fun x => wave0 x / ∫ t in (0:ℝ)..1, wave0 t

theorem sin_int (a b : ℝ) : IntervalIntegrable (fun t => Real.sin t⁻¹) volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (Real.measurable_sin.comp measurable_inv).aestronglyMeasurable (.of_forall fun t => ?_)
  simpa using Real.abs_sin_le_one _

theorem wave0_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt wave0 (Real.sin x⁻¹) x :=
  (intervalIntegral.integral_hasDerivAt_right (sin_int 0 x)
    (Real.measurable_sin.comp measurable_inv).stronglyMeasurable.stronglyMeasurableAtFilter
    (Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ hx))).const_add 2

theorem wave0_cont : Continuous wave0 :=
  continuous_const.add (intervalIntegral.continuous_primitive sin_int 0)

theorem wave0_ge {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 ≤ wave0 x := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 1)
    (f := fun t => Real.sin t⁻¹) fun t _ => by simpa using Real.abs_sin_le_one _
  rw [Real.norm_eq_abs, sub_zero, one_mul, abs_of_nonneg hx.1] at h
  have := (abs_le.1 h).1
  unfold wave0; linarith [hx.2]

theorem total_pos : 0 < ∫ t in (0:ℝ)..1, wave0 t := by
  have h := intervalIntegral.integral_mono_on (f := fun _ => (1:ℝ)) zero_le_one
    (intervalIntegrable_const (μ := volume)) (wave0_cont.intervalIntegrable 0 1) fun x hx => wave0_ge hx
  simp at h; linarith

theorem wavy_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : wavy x = wave0 x / ∫ t in (0:ℝ)..1, wave0 t :=
  indicator_of_mem hx _

theorem wavy_unit : FreeCuts.IsDensity wavy where
  meas := (wave0_cont.measurable.div_const _).indicator measurableSet_Icc
  nonneg x := indicator_nonneg (fun x hx => div_nonneg (zero_le_one.trans (wave0_ge hx)) total_pos.le) x
  outside x hx := indicator_of_notMem hx _
  integrable := by
    rw [wavy, integrable_indicator_iff measurableSet_Icc]
    exact (wave0_cont.div_const _).continuousOn.integrableOn_Icc
  total := by
    rw [intervalIntegral.integral_congr (g := fun x => wave0 x / ∫ t in (0:ℝ)..1, wave0 t) fun x hx =>
      wavy_eq (by rwa [uIcc_of_le zero_le_one] at hx), intervalIntegral.integral_div,
      div_self total_pos.ne']

theorem wavy_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt wavy (Real.sin x⁻¹ / ∫ t in (0:ℝ)..1, wave0 t) x :=
  ((wave0_deriv hx.1.ne').div_const _).congr_of_eventuallyEq <| by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using wavy_eq (Ioo_subset_Icc_self hy)

theorem wavy_smooth {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ContDiffAt ℝ 2 wavy x := by
  have h : ContDiffOn ℝ (1 + 1) wavy (Ioo 0 1) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun y hy => (wavy_deriv hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h1 : ContDiffOn ℝ 1 (fun y : ℝ => Real.sin y⁻¹ / ∫ t in (0:ℝ)..1, wave0 t) (Ioo 0 1) :=
      ((Real.contDiff_sin.comp_contDiffOn (contDiffOn_id.inv fun y (hy : y ∈ Ioo (0:ℝ) 1) => hy.1.ne')).div_const _)
    exact h1.congr fun y hy => (wavy_deriv hy).deriv
  exact (h.contDiffAt (Ioo_mem_nhds hx.1 hx.2)).of_le (by norm_num)

/-- Almost every observation lies in (0,1), where the slope is not zero. -/
theorem wavy_ae : ∀ᵐ x ∂law wavy, x ∈ Ioo (0:ℝ) 1 ∧ deriv wavy x ≠ 0 := by
  have hc : (range fun k : ℤ => ((k:ℝ) * Real.pi)⁻¹).Countable := countable_range _
  rw [law, ae_withDensity_iff wavy_unit.meas.ennreal_ofReal]
  filter_upwards [compl_mem_ae_iff.2 (hc.measure_zero volume), compl_mem_ae_iff.2
    ((Set.toFinite {(0:ℝ), 1}).measure_zero volume)] with x h1 h2 h3
  have h4 : x ∈ Icc (0:ℝ) 1 := by
    by_contra h; exact h3 (by simp [wavy_unit.outside x h])
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h2
  have h5 : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne h4.1 (Ne.symm h2.1), lt_of_le_of_ne h4.2 h2.2⟩
  refine ⟨h5, ?_⟩
  rw [(wavy_deriv h5).deriv]
  refine div_ne_zero (fun h => h1 ?_) total_pos.ne'
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
  exact ⟨k, by simp only; rw [hk, inv_inv]⟩

theorem wavy_mass : slopeMass wavy = 1 := by
  have := (unit_density wavy_unit).prob
  exact (measureReal_congr (eventuallyEqSet_univ.2 (wavy_ae.mono fun x h => h.2))).trans probReal_univ

/-- **The example is not tame**: its slope changes sign infinitely often. -/
theorem wavy_not_shape : ¬ Shape wavy := by
  intro hf
  obtain ⟨Z, hZ⟩ := hf.pieces
  obtain ⟨b, hb, hb1, hbZ⟩ : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ z ∈ Z, z ∉ Ioo 0 b := by
    have h1 : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ z ∈ Z, z ∉ Ioo 0 b := by
      refine (Finset.eventually_all Z).2 fun z _ => ?_
      rcases le_or_gt z 0 with h | h
      · exact .of_forall fun b h' => h'.1.not_ge h
      · filter_upwards [Ioo_mem_nhdsGT h] with b hb h' using h'.2.not_gt hb.2
    obtain ⟨b, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨b, h3.1, h3.2, h2⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / b)
  have hk0 : (0:ℝ) < k := (by positivity : (0:ℝ) < 1 / b).trans hk
  have hbk : 1 < k * b := by rwa [div_lt_iff₀ hb] at hk
  have hp := Real.pi_gt_three
  have mem {y : ℝ} (hy : (k:ℝ) ≤ y) : y⁻¹ ∈ Ioo 0 b := by
    have : 0 < y := hk0.trans_le hy
    refine ⟨inv_pos.2 this, ?_⟩
    rw [inv_lt_iff_one_lt_mul₀ this]; nlinarith
  have m1 : (k * Real.pi : ℝ)⁻¹ ∈ Ioo 0 b := mem (by nlinarith)
  have m2 : (k * (2 * Real.pi) + Real.pi / 2 : ℝ)⁻¹ ∈ Ioo 0 b := mem (by nlinarith)
  have sub {x : ℝ} (h : x ∈ Ioo 0 b) : x ∈ Ioo (0:ℝ) 1 := ⟨h.1, h.2.trans hb1⟩
  have d2 : deriv wavy (k * (2 * Real.pi) + Real.pi / 2 : ℝ)⁻¹ ≠ 0 := by
    rw [(wavy_deriv (sub m2)).deriv, inv_inv, Real.sin_add_pi_div_two, Real.cos_nat_mul_two_pi]
    exact div_ne_zero one_ne_zero total_pos.ne'
  have flat (c : ℝ) (h : ∀ x ∈ Ioo 0 b, wavy x = c) : False := d2 <| by
    refine ((hasDerivAt_const _ c).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds m2.1 m2.2] with y hy using h y hy
  rcases hZ 0 b hb hbZ with h | ⟨c, -, h⟩ | h
  · exact flat 0 h
  · exact flat c h
  · refine h.slope _ m1 ?_
    rw [(wavy_deriv (sub m1)).deriv, inv_inv, Real.sin_nat_mul_pi, zero_div]

/-- **The example.** The variance is at least `(v - o(1)) n`, with the `v` of the normal limit. -/
theorem wavy_variance : ∃ v : ℝ≥0, 0 < v ∧
    (∀ f D, Shape f → IsDomain f D → HasNormalLimit v f D) ∧ ∀ c < (v : ℝ), ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[fun X => (least wavy (Icc 0 1) X : ℝ); samples wavy n] ∧
      c * n ≤ Var[fun X => (greatest wavy (Icc 0 1) X : ℝ); samples wavy n] := by
  obtain ⟨v, hv, h1, h⟩ := variance_lower
  exact ⟨v, hv, h1, fun c hc => h wavy _ (unit_density wavy_unit) (unit_domain wavy_unit)
    (wavy_ae.mono fun x hx _ => (wavy_smooth hx.1).of_le (by norm_num)) c (by rwa [wavy_mass, mul_one])⟩

/-! ### The density 1/2 + x -/

/-- The density 1/2 + x on [0,1]. -/
def ramp : ℝ → ℝ := (Icc 0 1).indicator fun x => 1/2 + x

theorem ramp_unit : FreeCuts.IsDensity ramp where
  meas := (measurable_const.add measurable_id).indicator measurableSet_Icc
  nonneg x := indicator_nonneg (fun x hx => by linarith [hx.1]) x
  outside x hx := indicator_of_notMem hx _
  integrable := by
    rw [ramp, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.add continuous_id).continuousOn.integrableOn_Icc
  total := by
    rw [intervalIntegral.integral_congr (f := ramp) (g := fun x => 1/2 + x) fun x hx =>
      indicator_of_mem (s := Icc (0:ℝ) 1) (by rwa [uIcc_of_le zero_le_one] at hx) _,
      intervalIntegral.integral_add (f := fun _ => (1/2:ℝ)) (g := fun x => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1), integral_id]
    simp; norm_num

/-- The hypotheses of `variance_lower` hold for 1/2 + x, with `P(f'(X) ≠ 0) = 1`. -/
theorem ramp_example : Density ramp ∧ IsDomain ramp (Icc 0 1) ∧
    (∀ᵐ x ∂law ramp, deriv ramp x ≠ 0 → ContDiffAt ℝ 1 ramp x) ∧ slopeMass ramp = 1 := by
  have := (unit_density ramp_unit).prob
  have key : ∀ᵐ x ∂law ramp, ContDiffAt ℝ 1 ramp x ∧ deriv ramp x ≠ 0 := by
    rw [law, ae_withDensity_iff ramp_unit.meas.ennreal_ofReal]
    filter_upwards [compl_mem_ae_iff.2 ((Set.toFinite {(0:ℝ), 1}).measure_zero volume)] with x h2 h3
    have h4 : x ∈ Icc (0:ℝ) 1 := by
      by_contra h; exact h3 (by simp [ramp_unit.outside x h])
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h2
    have e : ramp =ᶠ[𝓝 x] fun x => 1/2 + x := by
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne h4.1 (Ne.symm h2.1)) (lt_of_le_of_ne h4.2 h2.2)]
        with y hy using indicator_of_mem (Ioo_subset_Icc_self hy) _
    refine ⟨(contDiffAt_const.add contDiffAt_id).congr_of_eventuallyEq e, ?_⟩
    rw [(((hasDerivAt_id' x).const_add (1/2)).congr_of_eventuallyEq e).deriv]
    exact one_ne_zero
  exact ⟨unit_density ramp_unit, unit_domain ramp_unit, key.mono fun x h _ => h.1,
    (measureReal_congr (eventuallyEqSet_univ.2 (key.mono fun x h => h.2))).trans probReal_univ⟩

end VarLower
