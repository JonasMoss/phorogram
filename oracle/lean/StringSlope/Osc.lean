module

public import StringSlope.Maximal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic

/-! # Two pointwise bounds for the slope

`exists_max`: a function G in L² with ∫ |g| ≤ G(x)(v-u) over all intervals [u,v] that contain x.
`exists_osc`: for short intervals, ∫ |g - g(x)| ≤ θ(x)(v-u) with θ small in L². -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot

variable {g : ℝ → ℝ} {η : ℝ}

theorem sq_int_eq (φ : ℝ → ℝ) : ∫ x in (0:ℝ)..1, φ x ^ 2 = ∫ x, φ x ^ 2 ∂unitVol := by
  rw [intervalIntegral.integral_of_le zero_le_one, unitVol]

theorem exists_max (hg : MemLp g 2 unitVol) : ∃ G : ℝ → ℝ, (∀ x, 0 ≤ G x) ∧ MemLp G 2 unitVol ∧
    ∫ x in (0:ℝ)..1, G x ^ 2 ≤ 128 * ∫ x in (0:ℝ)..1, g x ^ 2 ∧
    ∀ᵐ x ∂unitVol, ∀ u v, 0 ≤ u → u < v → v ≤ 1 → x ∈ Icc u v →
      ∫ t in u..v, |g t| ≤ G x * (v-u) := by
  have hfm : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  -- a measurable function on the line
  let g' := hg.aestronglyMeasurable.mk g
  have hg' : g =ᵐ[unitVol] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hm' : Measurable g' := hg.aestronglyMeasurable.measurable_mk
  let k (x : ℝ) : ℝ := (Ioc (0:ℝ) 1).indicator (fun x => |g' x|) x
  have hk : Measurable k := (by fun_prop : Measurable fun x => |g' x|).indicator measurableSet_Ioc
  have hk0 (x) : 0 ≤ k x := indicator_nonneg (fun _ _ => abs_nonneg _) x
  have hgi : Integrable g unitVol := hg.integrable one_le_two
  have hki : Integrable k := by
    have : IntegrableOn (fun x => |g' x|) (Ioc 0 1) := (hgi.congr hg').abs
    exact this.integrable_indicator measurableSet_Ioc
  let Q := maxFn fun t => ENNReal.ofReal (k t)
  have hQ : Measurable Q := maxFn_measurable _
  have hsq := maxFn_sq hk hk0 hki
  have hg2 : Integrable (fun x => g x ^ 2) unitVol := hg.integrable_sq
  have e1 : ∫⁻ x, ENNReal.ofReal (k x) ^ 2 = ENNReal.ofReal (∫ x, g x ^ 2 ∂unitVol) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg2 (ae_of_all _ fun _ => sq_nonneg _), unitVol,
      ← lintegral_indicator measurableSet_Ioc]
    have h1 := (ae_restrict_iff' measurableSet_Ioc).mp hg'
    refine lintegral_congr_ae (h1.mono fun x hx => ?_)
    simp only [k, indicator_apply]
    split_ifs with h2
    · rw [hx h2, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · simp
  rw [e1] at hsq
  have hfin : ∫⁻ x, Q x ^ 2 ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hsq
  have hae : ∀ᵐ x, Q x < ∞ := (ae_lt_top (hQ.pow_const 2) hfin).mono fun x hx => by
    by_contra h; rw [not_lt, top_le_iff] at h; rw [h] at hx; simp at hx
  let G (x : ℝ) : ℝ := 2 * (Q x).toReal
  have hG : Measurable G := hQ.ennreal_toReal.const_mul 2
  have hG0 (x) : 0 ≤ G x := by positivity
  have hG2 : ∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂unitVol ≤
      ENNReal.ofReal (128 * ∫ x, g x ^ 2 ∂unitVol) := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (G x ^ 2) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ x, 4 * Q x ^ 2 := by
        refine lintegral_congr_ae (hae.mono fun x hx => ?_)
        simp only [G]
        rw [mul_pow, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hx.ne]
        norm_num
      _ = 4 * ∫⁻ x, Q x ^ 2 := lintegral_const_mul _ (hQ.pow_const 2)
      _ ≤ 4 * (32 * ENNReal.ofReal (∫ x, g x ^ 2 ∂unitVol)) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]; norm_num
  have hGi : Integrable (fun x => G x ^ 2) unitVol :=
    ⟨(hG.pow_const 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
      exact hG2.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨G, hG0, (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mpr hGi, ?_, ?_⟩
  · rw [sq_int_eq, sq_int_eq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      hGi.1]
    refine ENNReal.toReal_le_of_le_ofReal ?_ hG2
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  · filter_upwards [ae_restrict_of_ae (s := Ioc (0:ℝ) 1) hae] with x hx u v hu huv hv hxI
    have h1 := mean_le_maxFn (h := fun t => ENNReal.ofReal (k t)) huv hxI
    have h2 : ∫⁻ t in Icc u v, ENNReal.ofReal (k t) = ENNReal.ofReal (∫ t in u..v, |g t|) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hki.integrableOn (ae_of_all _ hk0),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv.le]
      congr 1
      rw [intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_of_le huv.le]
      have h3 : ∀ᵐ t ∂volume.restrict (Ioc u v), g t = g' t :=
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hu hv) hg'
      refine integral_congr_ae ?_
      filter_upwards [h3, ae_restrict_mem measurableSet_Ioc] with t ht ht'
      simp only [k, indicator_of_mem (Ioc_subset_Ioc hu hv ht'), ht]
    rw [h2] at h1
    have h4 : 2 * Q x * ENNReal.ofReal (v-u) = ENNReal.ofReal (G x * (v-u)) := by
      rw [ENNReal.ofReal_mul (hG0 x), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hx.ne,
        ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hG0 x) (by linarith))).mp (h1.trans_eq h4)

theorem exists_osc (hg : MemLp g 2 unitVol) (hη : 0 < η) : ∃ (δ : ℝ) (θ : ℝ → ℝ), 0 < δ ∧
    (∀ x, 0 ≤ θ x) ∧ MemLp θ 2 unitVol ∧ ∫ x in (0:ℝ)..1, θ x ^ 2 ≤ η ∧
    ∀ᵐ x ∂unitVol, ∀ u v, 0 ≤ u → u < v → v ≤ 1 → v - u ≤ δ → x ∈ Icc u v →
      ∫ t in u..v, |g t - g x| ≤ θ x * (v-u) := by
  have hfm : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  set e := √(η/1000)
  have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have he2 : e^2 = η/1000 := Real.sq_sqrt (by positivity)
  obtain ⟨c, hc1, hc2⟩ := MemLp.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) hg
    (ENNReal.ofReal_pos.mpr he).ne'
  set d := fun x => g x - c x
  have hd : MemLp d 2 unitVol := hg.sub hc2
  have hdi : ∫ x in (0:ℝ)..1, d x ^ 2 ≤ e^2 := by
    have h1 := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hd
    rw [show eLpNorm d 2 unitVol = eLpNorm (g - ⇑c) 2 unitVol from rfl] at h1
    rw [h1, ENNReal.ofReal_le_ofReal_iff he.le] at hc1
    rw [sq_int_eq]
    have h0 : 0 ≤ ∫ x, d x ^ 2 ∂unitVol := integral_nonneg fun _ => sq_nonneg _
    have e2 : ∫ x, ‖d x‖ ^ (2:ℝ≥0∞).toReal ∂unitVol = ∫ x, d x ^ 2 ∂unitVol :=
      integral_congr_ae (ae_of_all _ fun x => by simp)
    rw [e2] at hc1
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) hc1 2
    rwa [← Real.rpow_natCast, ← Real.rpow_mul h0, show ((2:ℝ≥0∞).toReal)⁻¹ * ((2:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one] at h2
  obtain ⟨G, hG0, hG, hG2, hGx⟩ := exists_max hd
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0:ℝ) 1) c.continuous.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp hu e he
  refine ⟨δ/2, fun x => G x + (|d x| + e), by positivity,
    fun x => add_nonneg (hG0 x) (by positivity), hG.add (hd.abs.add (memLp_const e)), ?_, ?_⟩
  · have i1 := hG.integrable_sq
    have i2 := hd.integrable_sq
    rw [sq_int_eq]
    have hle : ∫ x, (G x + (|d x| + e))^2 ∂unitVol ≤
        ∫ x, (3 * G x ^ 2 + 3 * d x ^ 2 + 3*e^2) ∂unitVol := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (((i1.const_mul 3).add (i2.const_mul 3)).add (integrable_const _)) (ae_of_all _ fun x => ?_)
      have := sq_abs (d x)
      nlinarith [sq_nonneg (G x - |d x|), sq_nonneg (G x - e), sq_nonneg (|d x| - e)]
    have i12 : Integrable (fun x => 3 * G x ^ 2 + 3 * d x ^ 2) unitVol :=
      (i1.const_mul 3).add (i2.const_mul 3)
    rw [integral_add i12 (integrable_const _),
      integral_add (i1.const_mul 3) (i2.const_mul 3), integral_const_mul, integral_const_mul,
      ← sq_int_eq G, ← sq_int_eq d] at hle
    have h1 : unitVol.real univ = 1 := by simp [unitVol]
    simp only [integral_const, h1, one_smul] at hle
    nlinarith
  · filter_upwards [hGx, ae_restrict_mem measurableSet_Ioc] with x hx hx1 u v hu0 huv hv hδ' hxI
    have hsub : Ioc u v ⊆ Ioc 0 1 := Ioc_subset_Ioc hu0 hv
    have i1 : IntervalIntegrable d volume u v := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le]
      have h9 : IntegrableOn d (Ioc 0 1) volume := hd.integrable one_le_two
      exact h9.mono_set hsub
    have i2 : IntervalIntegrable g volume u v := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le]
      have h9 : IntegrableOn g (Ioc 0 1) volume := hg.integrable one_le_two
      exact h9.mono_set hsub
    have h1 : ∫ t in u..v, |g t - g x| ≤ ∫ t in u..v, (|d t| + (|d x| + e)) := by
      refine intervalIntegral.integral_mono_on huv.le (i2.sub intervalIntegrable_const).abs
        (i1.abs.add intervalIntegrable_const) fun t ht => ?_
      have h2 := hu t ⟨hu0.trans ht.1, ht.2.trans hv⟩ x (Ioc_subset_Icc_self hx1) (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hxI.1, hxI.2])
      rw [Real.dist_eq] at h2
      have e3 : g t - g x = d t - d x + (c t - c x) := by simp only [d]; ring
      rw [e3]
      have := abs_add_le (d t - d x) (c t - c x)
      have := abs_sub (d t) (d x)
      linarith
    rw [intervalIntegral.integral_add i1.abs intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    have := hx u v hu0 huv hv hxI
    nlinarith

/-- Integrals over small sets are small. -/
theorem small_sets (hg : MemLp g 2 unitVol) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ A : Set ℝ, MeasurableSet A → unitVol.real A ≤ δ → ∫ x in A, g x ^ 2 ∂unitVol ≤ η := by
  have hfm : IsFiniteMeasure unitVol := by unfold unitVol; infer_instance
  have hi := hg.integrable_sq
  obtain ⟨δ, hδ, h2⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := unitVol)
    (f := fun x => ENNReal.ofReal (g x ^ 2)) (by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.mpr hη).ne'
  obtain ⟨δ', hδ'0, hδ'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
  have h0 : (0:ℝ) < δ' := by exact_mod_cast hδ'0
  refine ⟨δ', h0, fun A hA hs => ?_⟩
  have h3 := h2 A (lt_of_le_of_lt (by
    rw [← ENNReal.ofReal_toReal (measure_ne_top unitVol A), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hs) hδ')
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    hi.integrableOn.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hη.le h3.le

end OracleCount.StringSlope
