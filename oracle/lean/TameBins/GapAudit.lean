module

public import TameBins.GapAll
import Mathlib.Tactic

/-!
# What the gap law says

Checks of the statement `GapLaw`:

* `gapLaw_all`: the variance in it is that of the normal limit, `limitVar`.
* `gap_mean`: the mean of the gap, divided by `√n`, converges to `√(π/2) · ∑ √pₖ`.
* `gap_cov`: the least count and the gap are uncorrelated in the limit.
* `uniform_one`, `twoStep_two`: the uniform density and two steps.
* `mix_gap`: a density with a flat interval and a critical tail.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.GapAudit
open FlatPiece (rayleigh_sq rayleigh_mean)

variable {f : ℝ → ℝ} {D : Set ℝ}

theorem ray_int : Integrable (fun z : ℝ => z) rayleigh := by
  refine Integrable.mono' ((integrable_const (1:ℝ)).add rayleigh_sq) (by fun_prop) (.of_forall fun z => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|z| - 1), sq_abs z, abs_nonneg z]

theorem sum_mean (K : ℕ) (p : Fin K → ℝ) : ∫ z, z ∂((Measure.pi fun _ : Fin K => rayleigh).map
    fun z => ∑ k, p k * z k) = √(Real.pi / 2) * ∑ k, p k := by
  have hm (k : Fin K) := measurePreserving_eval (fun _ : Fin K => rayleigh) k
  have h2 (k : Fin K) : Integrable (fun z : Fin K → ℝ => p k * z k) (Measure.pi fun _ => rayleigh) :=
    ((hm k).integrable_comp_of_integrable ray_int).const_mul _
  have e (k : Fin K) : ∫ z : Fin K → ℝ, z k ∂(Measure.pi fun _ => rayleigh) = √(Real.pi / 2) := by
    rw [← rayleigh_mean]
    conv_rhs => rw [← (hm k).map_eq]
    rw [integral_map (hm k).measurable.aemeasurable (by fun_prop)]
  rw [integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), integral_finsetSum _ fun k _ => h2 k]
  simp only [integral_const_mul, e]
  rw [← Finset.sum_mul, mul_comm]

/-- **The mean of the gap.** -/
theorem gap_mean (hf : Shape f) (hg : GapEnds f) (hD : IsDomain f D) {K : ℕ} {J : Fin K → Set ℝ}
    (hJ : Flats f J) : Tendsto (fun n : ℕ =>
    (∫ X, ((greatest f D X : ℝ) - least f D X) ∂samples f n) / √n) atTop
      (𝓝 (√(Real.pi / 2) * ∑ k, √((law f).real (J k)))) := by
  obtain ⟨v, -, h⟩ := Last.gapLaw
  rw [← sum_mean K fun k => √((law f).real (J k))]
  exact (gapTo_sum (h f D hf hg hD) hJ).mean

/-- The least count and the gap are uncorrelated in the limit. -/
theorem gap_cov (hf : Shape f) (hg : GapEnds f) (hD : IsDomain f D) : Tendsto (fun n : ℕ =>
    ∫ X, centred (least f D) f n X * (((greatest f D X : ℝ) - least f D X) / √n) ∂samples f n) atTop (𝓝 0) := by
  obtain ⟨v, -, h⟩ := Last.gapLaw
  obtain ⟨K, J, hJ⟩ := exists_flats hf
  have h1 := (h f D hf hg hD K J hJ).2 (fun z => z.1 * z.2) (by fun_prop) ⟨1, fun z => by
    have a := norm_fst_le z; have b := norm_snd_le z
    rw [abs_mul]
    simp only [Real.norm_eq_abs] at a b
    nlinarith [abs_nonneg z.1, abs_nonneg z.2, norm_nonneg z, mul_le_mul a b (abs_nonneg _) (norm_nonneg z)]⟩
  rw [integral_map (by fun_prop) (by fun_prop), limitLaw,
    integral_prod_mul (fun x : ℝ => x) (fun z : Fin K → ℝ => ∑ k, √((law f).real (J k)) * z k)] at h1
  simpa using h1

theorem slopeMass_nn : ((slopeMass (gaussianPDFReal 0 1)).toNNReal : ℝ) = slopeMass (gaussianPDFReal 0 1) :=
  Real.coe_toNNReal _ measureReal_nonneg

/-- The constant is that of the normal limit. -/
theorem gap_const : ∃ v : ℝ≥0, 0 < v ∧ v = limitVar ∧ ∀ f D, Shape f → GapEnds f → IsDomain f D →
    Gap.HasGapLaw v f D := by
  obtain ⟨v, hv, h⟩ := Last.gapLaw
  refine ⟨v, hv, ?_, h⟩
  have hs := (normal_inClass 0 one_ne_zero)
  have hD := isDomain_univ (gaussianPDFReal 0 1)
  have h0 := (normal_plain 0 one_ne_zero).2
  have h1 := h _ _ hs.1 hs.2.2.1 hD 0 _ h0
  have h2 := gapLaw_plain hs.1 hD (normal_plain 0 one_ne_zero).1 0 _ h0
  have key (w : ℝ≥0) : ∫ z, z.1 ^ 2 ∂((limitLaw (w * (slopeMass (gaussianPDFReal 0 1)).toNNReal) 0).map
      fun z => (z.1, ∑ k, √((law (gaussianPDFReal 0 1)).real (Fin.elim0 k : Set ℝ)) * z.2 k)) =
      w * slopeMass (gaussianPDFReal 0 1) := by
    rw [integral_map (by fun_prop) (by fun_prop), limitLaw]
    have e := variance_id_gaussianReal (μ := 0) (v := w * (slopeMass (gaussianPDFReal 0 1)).toNNReal)
    rw [variance_eq_integral (by fun_prop)] at e
    simp only [id, integral_id_gaussianReal, sub_zero] at e
    rw [integral_fun_fst (f := fun x : ℝ => x ^ 2)]
    rw [e, NNReal.coe_mul, slopeMass_nn]; simp
  have hc : ∃ C, ∀ z : ℝ × ℝ, |z.1 ^ 2| ≤ C * (1 + ‖z‖ ^ 2) := ⟨1, fun z => by
    have a := norm_fst_le z
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    simp only [Real.norm_eq_abs] at a
    nlinarith [abs_nonneg z.1]⟩
  have e := tendsto_nhds_unique (h1.2 (fun z => z.1 ^ 2) (by fun_prop) hc)
    (h2.2 (fun z => z.1 ^ 2) (by fun_prop) hc)
  rw [key, key] at e
  have hm := masses hs.1 h0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hm
  rw [hm, mul_one, mul_one] at e
  exact NNReal.coe_injective e

/-- **The gap law**, with the variance of the normal limit. -/
theorem _root_.TameBins.gapLaw_all (hf : Shape f) (hg : GapEnds f) (hD : IsDomain f D) :
    Gap.HasGapLaw limitVar f D := by
  obtain ⟨v, -, rfl, h⟩ := gap_const
  exact h f D hf hg hD

/-- The uniform density: one Rayleigh variable with weight 1. -/
theorem uniform_one : Tendsto (fun n : ℕ => (∫ X, ((greatest uniform01 (Icc 0 1) X : ℝ) -
    least uniform01 (Icc 0 1) X) ∂samples uniform01 n) / √n) atTop (𝓝 √(Real.pi / 2)) := by
  have hm := masses uniform_inClass.1 uniform_flats
  have h := gap_mean uniform_inClass.1 uniform_inClass.2.2.1 uniform_inClass.2.2.2 uniform_flats
  have hs : slopeMass uniform01 = 0 := slopeMass_eq_zero
    (isStep_of_local uniform_inClass.1 {0, 1} fun x hx => uniform_local hx).deriv_eq_zero
  rw [hs, zero_add] at hm
  simp only [Fin.sum_univ_one] at hm h
  rwa [hm, Real.sqrt_one, mul_one] at h

/-- Two steps: two terms. -/
theorem twoStep_two : Tendsto (fun n : ℕ => (∫ X, ((greatest twoStep (Icc 0 3) X : ℝ) -
    least twoStep (Icc 0 3) X) ∂samples twoStep n) / √n) atTop (𝓝 √Real.pi) := by
  have h := gap_mean twoStep_inClass.1 twoStep_inClass.2.2.1 twoStep_inClass.2.2.2 twoStep_flats
  have e : √(Real.pi / 2) * ∑ k, √((law twoStep).real ((![Ioo (0 : ℝ) 1, Ioo (1 : ℝ) 3] : Fin 2 → Set ℝ) k)) = √Real.pi := by
    simp only [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoStep_mass.1, twoStep_mass.2]
    rw [← two_mul, ← mul_assoc, mul_comm _ (2:ℝ), mul_assoc, ← Real.sqrt_mul (by positivity)]
    rw [show Real.pi / 2 * (1 / 2) = Real.pi / 2 ^ 2 by ring, Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  rwa [e] at h

/-! ## A flat interval and a critical tail -/

/-- `1/2` on `[0,1)` and `1/(2 x log² x)` on `[e,∞)`. -/
def mix (x : ℝ) : ℝ := (Ico (0 : ℝ) 1).indicator (fun _ => 1 / 2) x + logSq x / 2

theorem e_gt : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
theorem mix_flat {x : ℝ} (h : x ∈ Ico (0 : ℝ) 1) : mix x = 1 / 2 := by
  have : x ∉ Ici (Real.exp 1) := fun h' => by have := e_gt; have := h.2; have : Real.exp 1 ≤ x := h'; linarith
  simp [mix, logSq, indicator_of_mem h, indicator_of_notMem this]
theorem mix_zero {x : ℝ} (h : x ∉ Ico (0 : ℝ) 1) (h' : x < Real.exp 1) : mix x = 0 := by
  have : x ∉ Ici (Real.exp 1) := not_le.2 h'
  simp [mix, logSq, indicator_of_notMem h, indicator_of_notMem this]
theorem mix_tail {x : ℝ} (h : Real.exp 1 ≤ x) : mix x = (2 * Real.log x ^ 2)⁻¹ / x := by
  have h1 : x ∉ Ico (0:ℝ) 1 := fun h' => by have := e_gt; linarith [h'.2]
  have h2 : 0 < x := (Real.exp_pos 1).trans_le h
  have h3 : 0 < Real.log x := one_pos.trans_le (one_le_log h)
  rw [mix, logSq, indicator_of_notMem h1, indicator_of_mem (mem_Ici.2 h)]
  field_simp; ring

theorem mix_density : Density mix := by
  have i1 : Integrable ((Ico (0 : ℝ) 1).indicator fun _ => (1 / 2 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  have i2 := logSq_density.integrable.div_const 2
  refine ⟨(measurable_const.indicator measurableSet_Ico).add (logSq_density.meas.div_const 2),
    fun x => add_nonneg (indicator_nonneg (fun _ _ => by norm_num) x) (div_nonneg (logSq_density.nonneg x) (by norm_num)),
    i1.add i2, ?_⟩
  simp only [mix]
  rw [integral_add i1 i2, integral_indicator measurableSet_Ico, integral_div]
  have := logSq_density.total
  simp [integral_div, this]; norm_num

theorem mix_d1 {y : ℝ} (hy : y ∈ Ioi (Real.exp 1)) : HasDerivAt (fun x => (2 * Real.log x ^ 2)⁻¹ / x)
    ((-(Real.log y ^ 3)⁻¹ - (2 * Real.log y ^ 2)⁻¹) / y ^ 2) y := by
  have h2 : 0 < y := (Real.exp_pos 1).trans hy
  have h3 : 0 < Real.log y := one_pos.trans_le (one_le_log (mem_Ici.2 (le_of_lt hy)))
  refine (((((Real.hasDerivAt_log h2.ne').pow 2).const_mul 2).inv (by simp only [Pi.pow_apply]; positivity)).div (hasDerivAt_id y) h2.ne').congr_deriv ?_
  simp only [Pi.pow_apply, Pi.inv_apply, id]
  norm_num
  field_simp

theorem mix_d2 {y : ℝ} (hy : y ∈ Ioi (Real.exp 1)) :
    HasDerivAt (fun y => (-(Real.log y ^ 3)⁻¹ - (2 * Real.log y ^ 2)⁻¹) / y ^ 2)
    ((3 * (Real.log y ^ 4)⁻¹ + 3 * (Real.log y ^ 3)⁻¹ + (Real.log y ^ 2)⁻¹) / y ^ 3) y := by
  have h2 : 0 < y := (Real.exp_pos 1).trans hy
  have h3 : 0 < Real.log y := one_pos.trans_le (one_le_log (mem_Ici.2 (le_of_lt hy)))
  have hl := Real.hasDerivAt_log h2.ne'
  refine ((((hl.pow 3).inv (by simp only [Pi.pow_apply]; positivity)).neg.sub
    (((hl.pow 2).const_mul 2).inv (by simp only [Pi.pow_apply]; positivity))).div (hasDerivAt_pow 2 y) (by positivity)).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.neg_apply, Pi.inv_apply, Pi.sub_apply]
  norm_num
  field_simp; ring

theorem mix_smooth {y : ℝ} (hy : Real.exp 1 ≤ y) : ContDiffAt ℝ 2 (fun x => (2 * Real.log x ^ 2)⁻¹ / x) y := by
  have h2 : 0 < y := (Real.exp_pos 1).trans_le hy
  have h3 : 0 < Real.log y := one_pos.trans_le (one_le_log hy)
  exact ((contDiffAt_const.mul ((Real.contDiffAt_log.2 h2.ne').pow 2)).inv (by positivity)).div contDiffAt_id h2.ne'

theorem mix_inClass : Shape mix ∧ LogShape mix ∧ GapEnds mix := by
  have e2 := e_gt
  have lg : ∀ x, Real.exp 1 ≤ x → 0 < x ∧ 0 < Real.log x := fun x hx =>
    ⟨(Real.exp_pos 1).trans_le hx, one_pos.trans_le (one_le_log hx)⟩
  refine inClass mix_density {0, 1, Real.exp 1} (fun x hx => ?_) ?_ ?_ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases lt_or_gt_of_ne hx.1 with h | h
    · exact .inl ⟨0, (eventually_lt_nhds h).mono fun y hy => mix_zero (fun h => hy.not_ge h.1) (by linarith)⟩
    rcases lt_or_gt_of_ne hx.2.1 with h' | h'
    · refine .inl ⟨1 / 2, ?_⟩
      filter_upwards [eventually_gt_nhds h, eventually_lt_nhds h'] with y a b
      exact mix_flat ⟨a.le, b⟩
    rcases lt_or_gt_of_ne hx.2.2 with h'' | h''
    · refine .inl ⟨0, ?_⟩
      filter_upwards [eventually_gt_nhds h', eventually_lt_nhds h''] with y a b
      exact mix_zero (fun h => h.2.not_gt a) b
    · obtain ⟨p, q⟩ := lg x h''.le
      refine .inr (.of_eqOn isOpen_Ioi h'' (fun y hy => mix_tail (le_of_lt hy)) (fun y hy => mix_d1 hy)
        (fun y hy => mix_d2 hy) (mix_smooth h''.le) (by positivity) (div_ne_zero (ne_of_lt ?_) (by positivity))
        (by positivity))
      have : 0 < (Real.log x ^ 3)⁻¹ := by positivity
      have : 0 < (2 * Real.log x ^ 2)⁻¹ := by positivity
      linarith
  · refine .log_tail (φ := fun u => (2 * u ^ 2)⁻¹) (φ₁ := fun u => -(u ^ 3)⁻¹) (φ₂ := fun u => 3 * (u ^ 4)⁻¹) (L := 2)
      ((eventually_ge_atTop _).mono fun x hx => mix_tail hx) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with u hu
      refine (((hasDerivAt_pow 2 u).const_mul 2).inv (by positivity)).congr_deriv ?_
      norm_num; field_simp
    · filter_upwards [eventually_gt_atTop 0] with u hu
      refine ((hasDerivAt_pow 3 u).inv (by positivity)).neg.congr_deriv ?_
      norm_num; field_simp
    · filter_upwards [eventually_gt_atTop 0] with u hu; positivity
    · filter_upwards [eventually_gt_atTop 0] with u hu
      exact neg_nonpos.2 (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with u hu; positivity
    · filter_upwards [eventually_gt_atTop 0] with u hu
      exact (analyticAt_const.mul (analyticAt_id.pow 2)).inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 (ne_of_gt hu)))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with u hu
      field_simp
    · have : Tendsto (fun u : ℝ => 6 * (u ^ 2)⁻¹) atTop (𝓝 (6 * 0)) :=
        ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop).const_mul 6
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with u hu
      field_simp; norm_num
  · exact .of_zero (Or.inr rfl) ((eventually_lt_atBot 0).mono fun y hy => mix_zero (fun h => hy.not_ge h.1) (by linarith))
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨⟨.of_const (c := 1 / 2) (Or.inl rfl) ?_, .of_const (c := 0) (Or.inr rfl) ?_⟩,
      ⟨.of_const (c := 0) (Or.inl rfl) ?_, .of_const (c := 1 / 2) (Or.inr rfl) ?_⟩,
      .of_eq (Or.inl rfl) (eventually_nhdsWithin_of_forall fun y hy => mix_tail (le_of_lt hy))
        ((mix_smooth le_rfl).of_le (by norm_num)) ?_, .of_const (c := 0) (Or.inr rfl) ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with y hy using mix_flat ⟨hy.1.le, hy.2⟩
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
      exact mix_zero (fun h => hy.not_ge h.1) (by linarith)
    · filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ) < Real.exp 1 by linarith)] with y hy
      exact mix_zero (fun h => h.2.not_gt hy.1) hy.2
    · filter_upwards [Ioo_mem_nhdsLT (one_pos : (0:ℝ) < 1)] with y hy using mix_flat ⟨hy.1.le, hy.2⟩
    · simp [Real.exp_pos]
    · filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ) < Real.exp 1 by linarith)] with y hy
      exact mix_zero (fun h => h.2.not_gt hy.1) hy.2

/-- There is one flat interval. -/
theorem mix_flats : Flats mix ![Ioo (0 : ℝ) 1] := by
  have e2 := e_gt
  have f1 : IsFlat mix (Ioo 0 1) := isFlat_Ioo one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    fun x hx => mix_flat (Ioo_subset_Ico_self hx)
  refine ⟨fun k => by fin_cases k; exact f1, fun S hS => ⟨0, ?_, fun k _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨c, hc, h⟩ := hS.sides
  have hs := hS.isOpen
  have h0 : ∀ x ∈ S, 0 < x := fun x hx => by
    by_contra h0
    refine hc.ne' (eq_of_near (h x hx).1 ?_)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    exact mix_zero (fun h' => h0 (h'.1.trans_lt hy)) (by linarith)
  have tail : ∀ x ∈ S, x < Real.exp 1 := fun x hx => by
    by_contra h1
    obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx) : S ∈ 𝓝[>] x)
    have hb : x < b := hb
    -- a point z of S beyond x: f' < 0 there, but f = c on both sides
    obtain ⟨z, z1, z2⟩ := exists_between hb
    have hz : z ∈ S := hb' ⟨z1, z2⟩
    have hze : z ∈ Ioi (Real.exp 1) := lt_of_le_of_lt (not_lt.1 h1) z1
    have hd := mix_d1 hze
    have ec : (fun x => (2 * Real.log x ^ 2)⁻¹ / x) =ᶠ[𝓝[>] z] fun _ => c := by
      filter_upwards [(h z hz).2, self_mem_nhdsWithin] with y hy (hy' : z < y)
      rw [← mix_tail (le_of_lt (lt_trans hze hy')), hy]
    have cont : (2 * Real.log z ^ 2)⁻¹ / z = c :=
      tendsto_nhds_unique (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' ec.symm)
    have h3 := (hasDerivWithinAt_const z (Ioi z) c).congr_of_eventuallyEq ec cont
    have h4 := (uniqueDiffWithinAt_Ioi z).eq_deriv _ hd.hasDerivWithinAt h3
    have p : 0 < z := (Real.exp_pos 1).trans hze
    have q : 0 < Real.log z := one_pos.trans_le (one_le_log (mem_Ici.2 (le_of_lt hze)))
    refine div_ne_zero (ne_of_lt ?_) (by positivity) h4
    have : 0 < (Real.log z ^ 3)⁻¹ := by positivity
    have : 0 < (2 * Real.log z ^ 2)⁻¹ := by positivity
    linarith
  intro x hx
  refine ⟨h0 x hx, ?_⟩
  by_contra h1
  refine hc.ne' (eq_of_near (h x hx).2 ?_)
  filter_upwards [Ioo_mem_nhdsGT (tail x hx)] with y hy
  exact mix_zero (fun h' => h1 (hy.1.trans h'.2)) hy.2

theorem mix_mass : (law mix).real (Ioo 0 1) = 1 / 2 := by
  have : law mix (Ioo 0 1) = ENNReal.ofReal (1 / 2) := by
    rw [law, withDensity_apply _ measurableSet_Ioo,
      setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => ENNReal.ofReal (1 / 2))
        fun x hx => by simp only [mix_flat (Ioo_subset_Ico_self hx)]]
    simp
  rw [measureReal_def, this, ENNReal.toReal_ofReal (by norm_num)]

/-- One flat interval of mass 1/2 and a critical tail: the mean of the gap, divided by `√n`,
converges to `√π / 2`. -/
theorem mix_gap : Tendsto (fun n : ℕ => (∫ X, ((greatest mix univ X : ℝ) -
    least mix univ X) ∂samples mix n) / √n) atTop (𝓝 (√Real.pi / 2)) := by
  have h := gap_mean mix_inClass.1 mix_inClass.2.2 (isDomain_univ mix) mix_flats
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, mix_mass] at h
  convert h using 2
  rw [← Real.sqrt_mul (by positivity), show Real.pi / 2 * (1 / 2) = Real.pi / 2 ^ 2 by ring,
    Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]

end TameBins.GapAudit
