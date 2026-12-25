module

public import TameBins.ExampleLog
public import TameBins.ExampleHalfLine
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# The index of some densities

The index is `∞` for the normal density and for `1/(2√x)` on (0,1], 2 for `1/(x log² x)`, and 1 for
`1/(x log x (log log x)²)`.
-/

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f : ℝ → ℝ} {C : ℝ}

/-! ## From moments to the index -/

theorem poles_eq_empty (h : ∀ x, f x ≤ C) : poles f = ∅ :=
  eq_empty_of_forall_notMem fun _ hz => hz ⟨C, Eventually.of_forall h⟩

theorem ell_of_bounded (h : ∀ x, f x ≤ C) : ell f = Real.posLog := by
  ext x
  rw [ell, poles_eq_empty h, finsum_mem_empty, add_zero]

/-- All moments of `ell f` are finite. -/
theorem index_eq_top (h : ∀ q : ℝ≥0, ∫⁻ x, ENNReal.ofReal (ell f x ^ (q : ℝ) * f x) ≠ ∞) :
    index f = ⊤ := by
  rw [index, ENNReal.add_eq_top]
  exact Or.inr (ENNReal.eq_top_of_forall_nnreal_le fun q => le_iSup₂_of_le q (h q) le_rfl)

/-- The moments of `ell f` of order less than `p` are finite, those of order more than `p` are
not. -/
theorem index_eq (p : ℝ≥0)
    (h : ∀ q < p, ∫⁻ x, ENNReal.ofReal (ell f x ^ (q : ℝ) * f x) ≠ ∞)
    (h' : ∀ q > p, ∫⁻ x, ENNReal.ofReal (ell f x ^ (q : ℝ) * f x) = ∞) : index f = 1 + p := by
  rw [index]
  congr 1
  refine le_antisymm (iSup₂_le fun q hq => ?_) (ENNReal.le_of_forall_nnreal_lt fun q hq => ?_)
  · exact ENNReal.coe_le_coe.2 (not_lt.1 fun h1 => hq (h' q h1))
  · exact le_iSup₂_of_le q (h q (ENNReal.coe_lt_coe.1 hq)) le_rfl

/-- A tail at least `c/(x log x)` is not integrable. -/
theorem not_integrable_of_logTail {g : ℝ → ℝ}
    (h : (fun x => (x * Real.log x)⁻¹) =O[atTop] g) : ¬Integrable g := by
  have hd : ∀ᶠ x in atTop, HasDerivAt (fun x => Real.log (Real.log x)) (x * Real.log x)⁻¹ x := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have h1 := Real.log_pos hx
    refine ((Real.hasDerivAt_log h1.ne').comp x
      (Real.hasDerivAt_log (one_pos.trans hx).ne')).congr_deriv ?_
    rw [mul_inv, mul_comm]
  rw [← integrableOn_univ]
  exact not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter atTop univ_mem
    (hd.mono fun x hx => hx.differentiableAt)
    (tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
    ((EventuallyEq.isBigO (hd.mono fun x hx => hx.deriv)).trans h)

theorem moment_eq_top {q : ℝ} (hf : Density f) (h : ∀ x, f x ≤ C)
    (hO : (fun x => (x * Real.log x)⁻¹) =O[atTop] fun x => Real.log x ^ q * f x) :
    ∫⁻ x, ENNReal.ofReal (ell f x ^ q * f x) = ∞ := by
  rw [ell_of_bounded h]
  by_contra h1
  have hm : Measurable fun x => Real.posLog x ^ q * f x :=
    (Real.continuous_posLog.measurable.pow_const q).mul hf.meas
  refine not_integrable_of_logTail (hO.trans (EventuallyEq.isBigO ?_))
    ((lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable (ae_of_all _ fun x =>
      mul_nonneg (Real.rpow_nonneg Real.posLog_nonneg q) (hf.nonneg x))).1 h1)
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Real.posLog_eq_log (hx.trans (le_abs_self x))]

/-! ## The normal density -/

/-- **The index of a normal density is infinite.** -/
theorem normal_index (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : index (gaussianPDFReal μ v) = ⊤ := by
  have hb : ∀ x, gaussianPDFReal μ v x ≤ (√(2 * Real.pi * v))⁻¹ := fun x => by
    rw [gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  refine index_eq_top fun q => ?_
  rw [ell_of_bounded hb]
  have h1 : Integrable (fun x : ℝ => |x| ^ (q : ℝ)) (gaussianReal μ v) := by
    simpa using (memLp_id_gaussianReal (μ := μ) (v := v) q).integrable_norm_rpow'
  have h2 : ∫⁻ x, ENNReal.ofReal (|x| ^ (q : ℝ)) ∂gaussianReal μ v < ∞ := h1.lintegral_lt_top
  rw [gaussianReal_of_var_ne_zero μ hv, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF μ v) (by fun_prop)] at h2
  refine ne_top_of_le_ne_top h2.ne (lintegral_mono fun x => ?_)
  rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg μ v x), mul_comm]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg μ v x))
  exact Real.rpow_le_rpow Real.posLog_nonneg (Real.posLog_le_abs x) q.2

/-! ## The tail `1/(x log² x)` -/

theorem logSq_of_mem {x : ℝ} (hx : x ∈ Ici (Real.exp 1)) : logSq x = 1 / (x * Real.log x ^ 2) :=
  indicator_of_mem hx _

theorem logSq_le (x : ℝ) : logSq x ≤ 1 := by
  by_cases hx : x ∈ Ici (Real.exp 1)
  · have h1 := one_le_log hx
    have h2 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    rw [logSq_of_mem hx, div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le h2 (one_le_pow₀ h1)
  · rw [logSq, indicator_of_notMem hx]; exact zero_le_one

/-- **The index of `1/(x log² x)` is 2.** -/
theorem logSq_index : index logSq = 2 := by
  have h2 : (2 : ℝ≥0∞) = 1 + (1 : ℝ≥0) := by norm_num
  rw [h2]
  refine index_eq 1 (fun q hq => ?_) fun q hq => moment_eq_top logSq_density logSq_le ?_
  · have hq' : (q : ℝ) - 1 < 0 := sub_neg.2 (by exact_mod_cast hq)
    rw [ell_of_bounded logSq_le]
    have h1 : IntegrableOn (fun x => Real.log x ^ ((q : ℝ) - 1 - 1) / x) (Ioi (Real.exp 1)) := by
      refine integrableOn_Ioi_deriv_of_nonneg' (l := 0)
        (g := fun x => ((q : ℝ) - 1)⁻¹ * Real.log x ^ ((q : ℝ) - 1)) (fun x hx => ?_)
        (fun x hx => ?_) ?_
      · have h0 : 0 < x := (Real.exp_pos 1).trans_le hx
        have h1 : 0 < Real.log x := one_pos.trans_le (one_le_log hx)
        refine (((Real.hasDerivAt_log h0.ne').rpow_const (Or.inl h1.ne')).const_mul
          _).congr_deriv ?_
        field_simp [hq'.ne]
      · have h0 : 0 < x := (Real.exp_pos 1).trans hx
        have h1 : 0 < Real.log x := one_pos.trans_le (one_le_log (le_of_lt hx))
        positivity
      · have := (tendsto_rpow_neg_atTop (neg_pos.2 hq')).comp Real.tendsto_log_atTop
        simpa [Function.comp_def] using this.const_mul ((q : ℝ) - 1)⁻¹
    have h3 : (fun x => Real.posLog x ^ (q : ℝ) * logSq x) =
        (Ici (Real.exp 1)).indicator fun x => Real.log x ^ ((q : ℝ) - 1 - 1) / x := by
      ext x
      by_cases hx : x ∈ Ici (Real.exp 1)
      · have h0 : 0 < x := (Real.exp_pos 1).trans_le hx
        have h1 : 0 < Real.log x := one_pos.trans_le (one_le_log hx)
        rw [indicator_of_mem hx, logSq_of_mem hx, Real.posLog_eq_log
          (((Real.one_le_exp zero_le_one).trans hx).trans (le_abs_self x)), sub_sub,
          Real.rpow_sub h1]
        norm_num
        field_simp
      · rw [indicator_of_notMem hx, logSq, indicator_of_notMem hx, mul_zero]
    have h4 : Integrable fun x => Real.posLog x ^ (q : ℝ) * logSq x := by
      rw [h3, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
      exact h1
    exact h4.lintegral_lt_top.ne
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have h0 : 0 < x := (Real.exp_pos 1).trans_le hx
    have h1 := one_le_log hx
    have h1' := one_pos.trans_le h1
    rw [logSq_of_mem hx, one_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    calc (x * Real.log x)⁻¹ = Real.log x ^ (1 : ℝ) * (1 / (x * Real.log x ^ 2)) := by
          rw [Real.rpow_one]; field_simp
      _ ≤ _ := by gcongr; exact_mod_cast hq.le

/-! ## The tail `1/(x log x (log log x)²)` -/

theorem logLog_of_mem {x : ℝ} (hx : x ∈ Ici (Real.exp (Real.exp 1))) :
    logLog x = 1 / (x * Real.log x * Real.log (Real.log x) ^ 2) := indicator_of_mem hx _

theorem logLog_le (x : ℝ) : logLog x ≤ 1 := by
  by_cases hx : x ∈ Ici (Real.exp (Real.exp 1))
  · obtain ⟨h0, h1, h2⟩ := logLog_facts hx
    have h3 : 1 ≤ Real.log x := (Real.one_le_exp zero_le_one).trans h1
    have h4 : 1 ≤ x := (Real.one_le_exp (Real.exp_pos 1).le).trans hx
    rw [logLog_of_mem hx, div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h3) (one_le_pow₀ h2)
  · rw [logLog, indicator_of_notMem hx]; exact zero_le_one

/-- **The index of `1/(x log x (log log x)²)` is 1**, the least possible value. -/
theorem logLog_index : index logLog = 1 := by
  have h2 : (1 : ℝ≥0∞) = 1 + (0 : ℝ≥0) := by simp
  rw [h2]
  refine index_eq 0 (fun q hq => absurd hq (not_lt.2 zero_le)) fun q hq =>
    moment_eq_top logLog_density logLog_le ?_
  have hq' : (0 : ℝ) < q / 2 := by have : (0 : ℝ) < q := hq; positivity
  have h3 := (isLittleO_log_rpow_atTop hq').comp_tendsto Real.tendsto_log_atTop
  refine IsBigO.of_bound 1 ?_
  filter_upwards [h3.bound one_pos, eventually_ge_atTop (Real.exp (Real.exp 1))] with x h hx
  obtain ⟨h0, h1, h2⟩ := logLog_facts hx
  have h1' : 0 < Real.log x := (Real.exp_pos 1).trans_le h1
  have h2' : 0 < Real.log (Real.log x) := one_pos.trans_le h2
  simp only [Function.comp, one_mul] at h
  rw [Real.norm_of_nonneg h2'.le, Real.norm_of_nonneg (by positivity)] at h
  have h5 : Real.log (Real.log x) ^ 2 ≤ Real.log x ^ (q : ℝ) := by
    calc Real.log (Real.log x) ^ 2 ≤ (Real.log x ^ ((q : ℝ) / 2)) ^ 2 := by gcongr
      _ = Real.log x ^ (q : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1'.le]; norm_num
  rw [logLog_of_mem hx, one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  calc (x * Real.log x)⁻¹ = Real.log (Real.log x) ^ 2 *
        (1 / (x * Real.log x * Real.log (Real.log x) ^ 2)) := by field_simp
    _ ≤ _ := by gcongr

/-! ## A pole of the form `1/√x` -/

theorem rootPole_poles : poles rootPole = {0} := by
  ext z
  simp only [poles, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro h
    by_contra hz
    refine h ?_
    rcases lt_or_gt_of_ne hz with h1 | h1
    · exact ⟨0, (eventually_lt_nhds h1).mono fun x hx => (rootPole_out fun h => hx.not_gt h.1).le⟩
    · refine ⟨1 / (2 * √(z / 2)), ?_⟩
      filter_upwards [eventually_gt_nhds (half_lt_self h1)] with x hx
      by_cases h2 : x ∈ Ioc (0 : ℝ) 1
      · rw [rootPole, indicator_of_mem h2]
        have : 0 < z / 2 := by positivity
        gcongr
      · rw [rootPole_out h2]; positivity
  · rintro rfl ⟨C, hC⟩
    have h1 : Tendsto (fun x : ℝ => 1 / 2 * x ^ (-(1 / 2) : ℝ)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).const_mul_atTop (by norm_num)
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨x, h3, h4, h5⟩ := ((h1.eventually_gt_atTop C).and
      (h2.and (hC.filter_mono nhdsWithin_le_nhds))).exists
    rw [rootPole_eq (Ioo_subset_Ioc_self h4)] at h5
    exact absurd h3 (not_lt.2 h5)

/-- The index of `1/(2√x)` on (0,1] is infinite. Here `ell x = |log x|` near the pole. -/
theorem rootPole_index : index rootPole = ⊤ := by
  refine index_eq_top fun q => ?_
  have hell : ∀ x, ell rootPole x = |Real.log x| := fun x => by
    rw [ell, rootPole_poles, finsum_mem_singleton, sub_zero, Real.abs_log_eq_posLog_add_posLog_inv]
  set t : ℝ := 1 / (4 * (q + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htq : t * q ≤ 1 / 4 := by
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1 : IntegrableOn (fun x : ℝ => (1 / t) ^ (q : ℝ) * x ^ (-(3 / 4) : ℝ)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _
  refine ne_top_of_le_ne_top ((integrable_indicator_iff measurableSet_Ioc).2 h1).lintegral_lt_top.ne
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · have h0 := hx.1
    have h2 := Real.abs_log_mul_self_rpow_lt x t h0 hx.2 ht0
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h0 t)] at h2
    have h3 : |Real.log x| ≤ 1 / t * x ^ (-t) := by
      rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact h2.le
    rw [hell, indicator_of_mem hx, rootPole_eq hx]
    calc |Real.log x| ^ (q : ℝ) * (1 / 2 * x ^ (-(1 / 2) : ℝ))
        ≤ (1 / t * x ^ (-t)) ^ (q : ℝ) * (1 * x ^ (-(1 / 2) : ℝ)) := by gcongr; norm_num
      _ = (1 / t) ^ (q : ℝ) * x ^ (-(t * q) - 1 / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h0.le, one_mul,
            mul_assoc, ← Real.rpow_add h0]
          ring_nf
      _ ≤ _ := by
          gcongr ?_ * ?_
          exact Real.rpow_le_rpow_of_exponent_ge h0 hx.2 (by linarith)
  · rw [indicator_of_notMem hx, rootPole_out hx, mul_zero]

end TameBins
