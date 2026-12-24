module

public import LineSlope.Choice
public import KernelPilot.Risk
public import KernelCv.Bias
public import Mathlib.Probability.IdentDistribIndep

/-! # The slope of a normal kernel estimate

`gaussSlope b X` is the derivative of the kernel estimate with a normal kernel and bandwidth b.
`slope_risk`: its mean squared L² error is at most ρ(b) + c/(n b³), where ρ(b) → 0 as b → 0 for
every density in H¹(ℝ). No correction at a boundary is needed. `gauss_slope_sharp`: with b n → 0
and n (b n)³ → ∞, for example b n = n^{-1/6}, there are caps β n → ∞ such that a measurable
minimizer of the criterion with this slope has the sharp constant. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk FrequencyRule
variable {f v : ℝ → ℝ} {n : ℕ} {b : ℝ}

/-- The derivative of the normal kernel. -/
def slopeKernel (b u : ℝ) : ℝ := -(u / b ^ 2) * gaussKernel b u

/-- The derivative of the kernel estimate. -/
def gaussSlope {n : ℕ} (b : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ := (∑ k, slopeKernel b (x - X k)) / n

theorem slopeKernel_cont (b : ℝ) : Continuous (slopeKernel b) := by
  have := gaussKernel_continuous b
  unfold slopeKernel; fun_prop

theorem gaussKernel_deriv (b u : ℝ) : HasDerivAt (gaussKernel b) (slopeKernel b u) u := by
  have h1 : HasDerivAt (fun u : ℝ => -(u / b) ^ 2 / 2) (-(2 * (u / b) * (1 / b)) / 2) u := by
    simpa using ((((hasDerivAt_id u).div_const b).pow 2).neg.div_const 2)
  refine (h1.exp.div_const (b * √(2 * Real.pi))).congr_deriv ?_
  rw [slopeKernel, gaussKernel]
  ring

/-! ### Size of the kernel -/

theorem slopeKernel_scale (hb : 0 < b) (u : ℝ) :
    slopeKernel b u = slopeKernel 1 (u / b) / b ^ 2 := by
  simp only [slopeKernel, gaussKernel]; field_simp

theorem gaussKernel_lim (hb : 0 < b) : Tendsto (gaussKernel b) (cocompact ℝ) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => |u| / b) (cocompact ℝ) atTop := by
    simpa [Real.norm_eq_abs] using (tendsto_norm_cocompact_atTop (E := ℝ)).atTop_div_const hb
  have h2 : Tendsto (fun u : ℝ => (|u| / b) ^ 2 / 2) (cocompact ℝ) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp h1).atTop_div_const two_pos
  have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).div_const (b * √(2 * Real.pi))
  rw [zero_div] at h3
  refine h3.congr fun u => ?_
  simp only [Function.comp, gaussKernel, div_pow, sq_abs, neg_div]

theorem slopeKernel_sq_int (hb : 0 < b) : Integrable fun u => slopeKernel b u ^ 2 := by
  have h1 : Integrable fun u => slopeKernel 1 u ^ 2 := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 2) (by norm_num)).const_mul
      (1 / (2 * Real.pi))
    refine h.congr (ae_of_all _ fun u => ?_)
    have h2 : (√(2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have h3 : Real.exp (-1 * u ^ 2) = Real.exp (-(u / 1) ^ 2 / 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [slopeKernel, gaussKernel, Real.rpow_two, h3]
    rw [mul_pow, div_pow (Real.exp _), mul_pow (1:ℝ), h2]
    ring
  have h2 := (h1.comp_div hb.ne').div_const (b ^ 4)
  refine h2.congr (ae_of_all _ fun u => ?_)
  simp only
  rw [slopeKernel_scale hb, div_pow]; ring

/-- The integral of the squared slope of the kernel with b = 1. -/
def slopeConst : ℝ := ∫ u, slopeKernel 1 u ^ 2

theorem slopeConst_nonneg : 0 ≤ slopeConst := integral_nonneg fun _ => sq_nonneg _

theorem slopeKernel_sq (hb : 0 < b) : ∫ u, slopeKernel b u ^ 2 = slopeConst / b ^ 3 := by
  have h1 (u : ℝ) : slopeKernel b u ^ 2 = slopeKernel 1 (u / b) ^ 2 / b ^ 4 := by
    rw [slopeKernel_scale hb, div_pow]; ring
  simp_rw [h1]
  rw [integral_div, Measure.integral_comp_div (fun u => slopeKernel 1 u ^ 2), abs_of_pos hb,
    smul_eq_mul, slopeConst]
  field_simp

theorem slopeKernel_memLp (hb : 0 < b) : MemLp (slopeKernel b) 2 volume :=
  (memLp_two_iff_integrable_sq (slopeKernel_cont b).aestronglyMeasurable).mpr
    (slopeKernel_sq_int hb)

theorem slopeKernel_bound (hb : 0 < b) : ∃ M, ∀ u, |slopeKernel b u| ≤ M := by
  refine ⟨1 / b * (1 / (b * √(2 * Real.pi))), fun u => ?_⟩
  have h1 : |u / b| * Real.exp (-(u / b) ^ 2 / 2) ≤ 1 := by
    have h2 := Real.add_one_le_exp ((u / b) ^ 2 / 2)
    have h3 : |u / b| ≤ Real.exp ((u / b) ^ 2 / 2) := by
      nlinarith [sq_nonneg (|u / b| - 1), sq_abs (u / b)]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr h3
  have e : |slopeKernel b u| =
      1 / b * (|u / b| * Real.exp (-(u / b) ^ 2 / 2) * (1 / (b * √(2 * Real.pi)))) := by
    rw [slopeKernel, abs_mul, abs_neg, abs_of_nonneg (gaussKernel_nonneg hb.le u), gaussKernel,
      show u / b ^ 2 = 1 / b * (u / b) by field_simp, abs_mul,
      abs_of_nonneg (show 0 ≤ 1 / b by positivity)]
    ring
  rw [e]
  gcongr
  exact mul_le_of_le_one_left (by positivity) h1

theorem gaussSlope_memLp (hb : 0 < b) (X : Fin n → ℝ) : MemLp (gaussSlope b X) 2 volume := by
  have h2 : MemLp (fun x => ∑ k, slopeKernel b (x - X k)) 2 volume :=
    memLp_finsetSum _ fun k _ =>
      (slopeKernel_memLp hb).comp_measurePreserving (measurePreserving_sub_right volume (X k))
  have h3 := h2.mul_const (n : ℝ)⁻¹
  simp only [← div_eq_mul_inv] at h3
  exact h3

theorem gaussSlope_joint (b : ℝ) : Measurable fun p : (Fin n → ℝ) × ℝ => gaussSlope b p.1 p.2 := by
  have := slopeKernel_cont b
  unfold gaussSlope
  exact Continuous.measurable (by fun_prop)

/-! ### The mean of the estimate is the smoothed slope -/

theorem slopePair (h : LineH1 f) : KernelCv.SlopePair f (deriv f) where
  usq := (memLp_two_iff_integrable_sq (lineH1_cont h).aestronglyMeasurable).mpr h.density.sq
  meas := measurable_deriv f
  sq := deriv_memLp h
  ftc := lineH1_ftc h

theorem smooth_slope (h : LineH1 f) (hb : 0 < b) (x : ℝ) :
    ∫ y, slopeKernel b (x - y) * f y = ∫ y, gaussKernel b (x - y) * deriv f y := by
  have hf := (slopePair h).usq
  have hd := deriv_memLp h
  have hK : MemLp (fun y => gaussKernel b (x - y)) 2 volume :=
    ((memLp_two_iff_integrable_sq (gaussKernel_continuous b).aestronglyMeasurable).mpr
      (gaussKernel_sq_integrable hb)).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)
  have hS : MemLp (fun y => slopeKernel b (x - y)) 2 volume :=
    (slopeKernel_memLp hb).comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have i1 : Integrable fun y => slopeKernel b (x - y) * f y := hS.integrable_mul hf
  have i2 : Integrable fun y => gaussKernel b (x - y) * deriv f y := hK.integrable_mul hd
  have hder (y : ℝ) : HasDerivAt (fun y => gaussKernel b (x - y)) (-slopeKernel b (x - y)) y := by
    have h1 : HasDerivAt (fun y => x - y) (-1) y := (hasDerivAt_id y).const_sub x
    exact ((gaussKernel_deriv b (x - y)).comp y h1).congr_deriv (by ring)
  have hC : ContDiff ℝ 1 fun y => gaussKernel b (x - y) := by
    unfold gaussKernel; fun_prop
  -- by parts on [-M,M]
  have h1 (M : ℝ) : ∫ y in -M..M, gaussKernel b (x - y) * deriv f y =
      gaussKernel b (x - M) * f M - gaussKernel b (x - -M) * f (-M) +
        ∫ y in -M..M, slopeKernel b (x - y) * f y := by
    have h2 := (hC.contDiffOn.absolutelyContinuousOnInterval
      (a := -M) (b := M)).integral_mul_deriv_eq_deriv_mul (h.ac (-M) M)
    simp only [(hder _).deriv, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at h2 ⊢
    exact h2
  set K := 1 + ((∫ y, f y ^ 2) + ∫ y, deriv f y ^ 2) / 2
  have hbd (y : ℝ) : |f y| ≤ K := (slopePair h).bound y
  have hend (g : ℝ → ℝ) (hg : Tendsto (fun M => x - g M) atTop (cocompact ℝ)) :
      Tendsto (fun M => gaussKernel b (x - g M) * f (g M)) atTop (𝓝 0) := by
    have h3 := ((gaussKernel_lim hb).comp hg).mul_const K
    rw [zero_mul] at h3
    refine squeeze_zero_norm (fun M => ?_) h3
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussKernel_nonneg hb.le _)]
    exact mul_le_mul_of_nonneg_left (hbd _) (gaussKernel_nonneg hb.le _)
  have e1 := hend (fun M => M) (((tendsto_atBot_add_const_left _ x
    tendsto_neg_atTop_atBot).mono_right atBot_le_cocompact).congr fun M => by ring)
  have e2 := hend (fun M => -M) (((tendsto_atTop_add_const_left _ x
    tendsto_id).mono_right atTop_le_cocompact).congr fun M => by simp)
  have l1 := intervalIntegral_tendsto_integral i1 tendsto_neg_atTop_atBot tendsto_id
  have l2 := intervalIntegral_tendsto_integral i2 tendsto_neg_atTop_atBot tendsto_id
  have l3 := (e1.sub e2).add l1
  rw [sub_zero, zero_add] at l3
  exact tendsto_nhds_unique (l3.congr fun M => (h1 M).symm) l2

/-! ### The bias vanishes -/

/-- The squared distance of v and its translate. -/
def shiftSq (v : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ := ∫⁻ x, ‖v (x - t) - v x‖ₑ ^ 2

theorem shiftSq_eq (hv : MemLp v 2 volume) (t : ℝ) :
    shiftSq v t = ‖KernelCv.moved hv (-t) - hv.toLp v‖ₑ ^ 2 := by
  have h1 : KernelCv.moved hv (-t) =ᵐ[volume] fun x => v (x + -t) :=
    (Lp.coeFn_compMeasurePreserving _ _).trans
      ((measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae_eq_comp hv.coeFn_toLp)
  rw [Lp.eNorm_def, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2)
    (f := ⇑(KernelCv.moved hv (-t) - hv.toLp v)) (by norm_num)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at this ⊢
  rw [this (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (KernelCv.moved hv (-t)) (hv.toLp v), h1, hv.coeFn_toLp]
    with x h2 h3 h4
  rw [h2, Pi.sub_apply, h3, h4, ← sub_eq_add_neg]

theorem shiftSq_tendsto (hv : MemLp v 2 volume) : Tendsto (shiftSq v) (𝓝 0) (𝓝 0) := by
  have h0 : KernelCv.moved hv 0 = hv.toLp v := by
    refine Lp.ext (((Lp.coeFn_compMeasurePreserving _ _).trans
      ((measurePreserving_add_right volume (0:ℝ)).quasiMeasurePreserving.ae_eq_comp
        hv.coeFn_toLp)).trans ?_)
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]; simp
  have h : Continuous fun t => ‖KernelCv.moved hv (-t) - hv.toLp v‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp
      (((KernelCv.moved_cont hv).comp continuous_neg).sub continuous_const).eNorm
  have h1 := h.tendsto 0
  simp only [neg_zero, h0, sub_self, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h1
  exact h1.congr fun t => (shiftSq_eq hv t).symm

theorem shiftSq_le (hv : MemLp v 2 volume) (t : ℝ) : shiftSq v t ≤ (2 * ‖hv.toLp v‖ₑ) ^ 2 := by
  have h1 : ‖KernelCv.moved hv (-t)‖ₑ = ‖hv.toLp v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, KernelCv.moved, Lp.norm_compMeasurePreserving]
  rw [shiftSq_eq hv]
  gcongr
  refine (eNorm_sub_le).trans_eq ?_
  rw [h1, two_mul]

theorem shift_joint (hv : Measurable v) (b : ℝ) :
    Measurable fun p : ℝ × ℝ => ‖v (p.1 - b * p.2) - v p.1‖ₑ ^ 2 :=
  ((hv.comp (by fun_prop)).sub (hv.comp measurable_fst)).eNorm.pow_const 2

/-- The bound for the squared bias. -/
def slopeBias (v : ℝ → ℝ) (b : ℝ) : ℝ≥0∞ := ∫⁻ z, shiftSq v (b * z) ∂stdNormal

theorem slopeBias_ne_top (hv : MemLp v 2 volume) (b : ℝ) : slopeBias v b ≠ ∞ := by
  refine ne_top_of_le_ne_top (KernelCv.gap_bound_ne_top hv)
    ((lintegral_mono fun z => shiftSq_le hv _).trans_eq ?_)
  simp

theorem slopeBias_tendsto (hm : Measurable v) (hv : MemLp v 2 volume) :
    Tendsto (slopeBias v) (𝓝 0) (𝓝 0) := by
  have h1 (z : ℝ) : Tendsto (fun b : ℝ => shiftSq v (b * z)) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun b : ℝ => b * z := by fun_prop
    have h3 := h2.tendsto 0
    simp only [zero_mul] at h3
    exact (shiftSq_tendsto hv).comp h3
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := stdNormal)
    (fun _ => (2 * ‖hv.toLp v‖ₑ) ^ 2)
    (Eventually.of_forall fun b => (shift_joint hm b).lintegral_prod_left')
    (Eventually.of_forall fun b => ae_of_all _ fun z => shiftSq_le hv (b * z))
    (by simpa using KernelCv.gap_bound_ne_top hv) (ae_of_all _ h1)
  rwa [lintegral_zero] at this

theorem slope_bias (hm : Measurable v) (hv : MemLp v 2 volume) (hb : 0 < b) :
    ∫⁻ x, ‖(∫ y, gaussKernel b (x - y) * v y) - v x‖ₑ ^ 2 ≤ slopeBias v b := by
  have h1 (x : ℝ) : ‖(∫ y, gaussKernel b (x - y) * v y) - v x‖ₑ ^ 2 ≤
      ∫⁻ z, ‖v (x - b * z) - v x‖ₑ ^ 2 ∂stdNormal := by
    have hmz : Measurable fun z => v (x - b * z) := hm.comp (by fun_prop)
    have hi : Integrable (fun z => v (x - b * z)) stdNormal :=
      ((memLp_two_iff_integrable_sq hmz.aestronglyMeasurable).mpr
        (smooth_integrable b hv.integrable_sq x hb)).integrable one_le_two
    have e : (∫ y, gaussKernel b (x - y) * v y) - v x =
        ∫ z, (v (x - b * z) - v x) ∂stdNormal := by
      rw [integral_sub hi (integrable_const _), smooth_eq hb]; simp
    rw [e]
    have h2 := lintegral_sq_le stdNormal (hmz.sub measurable_const (α := ℝ)).eNorm.aemeasurable
      (φ := fun z => ‖v (x - b * z) - v x‖ₑ)
    rw [measure_univ, one_mul] at h2
    refine le_trans ?_ h2
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  refine (lintegral_mono h1).trans_eq ?_
  rw [lintegral_lintegral_swap (shift_joint hm b).aemeasurable]
  rfl

/-! ### The variance -/

section risk
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Fin n → Ω → ℝ} {K : ℝ → ℝ}

/-- Mean squared error at one point, for any bounded continuous kernel K and target c. -/
theorem kernel_point (hf : SquareDensity f) (hn : 0 < n) (hK : Continuous K) {M : ℝ}
    (hM : ∀ u, |K u| ≤ M) (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    (hlaw : ∀ k, P.map (X k) = tailLaw f) (x c : ℝ) :
    ∫⁻ w, ‖(∑ k, K (x - X k w)) / n - c‖ₑ ^ 2 ∂P ≤ ‖(∫ y, K (x - y) * f y) - c‖ₑ ^ 2 +
      ENNReal.ofReal (1 / n * ∫ y, K (x - y) ^ 2 * f y) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : Continuous fun y => K (x - y) := hK.comp (continuous_const.sub continuous_id)
  let Z : Fin n → Ω → ℝ := fun k w => K (x - X k w)
  have hZm (k) : Measurable (Z k) := hK.measurable.comp (hX k)
  have hZ (k) : MemLp (Z k) 2 P :=
    MemLp.of_bound (hZm k).aestronglyMeasurable M (ae_of_all _ fun w => hM _)
  have hZi (k) : ∫ w, Z k w ∂P = ∫ y, K (x - y) * f y := by
    rw [← integral_tailLaw hf, ← hlaw k, integral_map (hX k).aemeasurable hK.aestronglyMeasurable]
  have hZs (k) : ∫ w, Z k w ^ 2 ∂P = ∫ y, K (x - y) ^ 2 * f y := by
    rw [← integral_tailLaw hf, ← hlaw k, integral_map (φ := X k) (f := fun y => K (x - y) ^ 2)
      (hX k).aemeasurable (hK.pow 2).aestronglyMeasurable]
  set m := ∫ y, K (x - y) * f y
  set v := ∫ y, K (x - y) ^ 2 * f y
  let S : Ω → ℝ := fun w => (n : ℝ)⁻¹ * ∑ k, Z k w
  have hS : MemLp S 2 P := (memLp_finsetSum _ fun k _ => hZ k).const_mul _
  have hSi : ∫ w, S w ∂P = m := by
    simp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hZ k).integrable (by norm_num)]
    simp_rw [hZi]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
  have hvar : variance S P ≤ 1 / n * v := by
    simp only [S]
    rw [variance_const_mul, show (fun w => ∑ k, Z k w) = ∑ k, Z k by ext w; simp,
      IndepFun.variance_sum (fun k _ => hZ k) fun i _ j _ hij =>
        (hind.indepFun hij).comp hK.measurable hK.measurable]
    have h1 : ∑ k, variance (Z k) P ≤ ∑ _k : Fin n, v := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine (variance_le_expectation_sq (hZm k).aestronglyMeasurable).trans_eq ?_
      rw [← hZs k]; rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    calc _ ≤ (n : ℝ)⁻¹ ^ 2 * (n * v) := by gcongr
      _ = _ := by field_simp
  have hD : MemLp (fun w => S w - c) 2 P := hS.sub (memLp_const _)
  have hrisk : ∫ w, (S w - c) ^ 2 ∂P ≤ (m - c) ^ 2 + 1 / n * v := by
    have h1 := variance_eq_sub hD
    rw [variance_sub_const hS.aestronglyMeasurable] at h1
    simp only [Pi.pow_apply] at h1
    rw [integral_sub (hS.integrable (by norm_num)) (integrable_const _), hSi] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    linarith
  have hv0 : 0 ≤ v := integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hf.nonneg y)
  have hG (w) : (∑ k, K (x - X k w)) / n = S w := by
    simp only [S, Z]; rw [div_eq_inv_mul]
  simp_rw [hG, enorm_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hD.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hrisk

theorem kernel_variance (hf : SquareDensity f) (hK : Continuous K) {M : ℝ}
    (hM : ∀ u, |K u| ≤ M) (hK2 : Integrable fun u => K u ^ 2) :
    ∫⁻ x, ENNReal.ofReal (1 / n * ∫ y, K (x - y) ^ 2 * f y) =
      ENNReal.ofReal ((∫ u, K u ^ 2) / n) := by
  have hi (x : ℝ) : Integrable fun y => K (x - y) ^ 2 * f y := by
    refine hf.integrable.bdd_mul (c := M ^ 2)
      ((hK.comp (continuous_const.sub continuous_id)).pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
  have h1 (x : ℝ) : ENNReal.ofReal (1 / n * ∫ y, K (x - y) ^ 2 * f y) =
      ENNReal.ofReal (1 / n) *
        ∫⁻ y, ENNReal.ofReal (K (x - y) ^ 2) * ENNReal.ofReal (f y) := by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal (hi x)
      (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (hf.nonneg y))]
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
  have hm : AEMeasurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (K (p.1 - p.2) ^ 2) * ENNReal.ofReal (f p.2)) (volume.prod volume) := by
    have : Continuous fun p : ℝ × ℝ => K (p.1 - p.2) ^ 2 := by fun_prop
    exact this.measurable.ennreal_ofReal.aemeasurable.mul
      hf.integrable.aemeasurable.ennreal_ofReal.comp_snd
  simp_rw [h1]
  rw [lintegral_const_mul'' _ hm.lintegral_prod_right', lintegral_lintegral_swap hm]
  have h2 (y : ℝ) : ∫⁻ x, ENNReal.ofReal (K (x - y) ^ 2) * ENNReal.ofReal (f y) =
      ENNReal.ofReal (∫ u, K u ^ 2) * ENNReal.ofReal (f y) := by
    have : Continuous fun x : ℝ => K (x - y) ^ 2 := by fun_prop
    rw [lintegral_mul_const _ this.measurable.ennreal_ofReal,
      lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (K x ^ 2)) y,
      ← ofReal_integral_eq_lintegral_ofReal hK2 (ae_of_all _ fun _ => sq_nonneg _)]
  simp_rw [h2]
  rw [lintegral_const_mul'' _ hf.integrable.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg), hf.total,
    ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end risk

/-! ### The risk of the slope -/

/-- **Risk of the kernel slope**, for every density in H¹(ℝ). -/
theorem slope_risk (h : LineH1 f) (hn : 0 < n) (hb : 0 < b) :
    Integrable (fun X : Fin n → ℝ => ∫ x, (gaussSlope b X x - deriv f x) ^ 2)
      (sampleLaw n (tailLaw f)) ∧
    ∫ X, (∫ x, (gaussSlope b X x - deriv f x) ^ 2) ∂sampleLaw n (tailLaw f) ≤
      (slopeBias (deriv f) b).toReal + slopeConst / (n * b ^ 3) := by
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by unfold sampleLaw; infer_instance
  set μ := sampleLaw n (tailLaw f)
  have hd := deriv_memLp h
  have hdm := measurable_deriv f
  obtain ⟨M, hM⟩ := slopeKernel_bound hb
  have hj : Measurable fun p : (Fin n → ℝ) × ℝ => (gaussSlope b p.1 p.2 - deriv f p.2) ^ 2 :=
    ((gaussSlope_joint b).sub (hdm.comp measurable_snd)).pow_const 2
  have hind : iIndepFun (fun k (X : Fin n → ℝ) => X k) μ :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have hlaw (k : Fin n) : μ.map (fun X => X k) = tailLaw f :=
    (measurePreserving_eval (fun _ : Fin n => tailLaw f) k).map_eq
  have h1 : ∫⁻ X, ENNReal.ofReal (∫ x, (gaussSlope b X x - deriv f x) ^ 2) ∂μ ≤
      ENNReal.ofReal ((slopeBias (deriv f) b).toReal + slopeConst / (n * b ^ 3)) := by
    have e1 (X : Fin n → ℝ) : ENNReal.ofReal (∫ x, (gaussSlope b X x - deriv f x) ^ 2) =
        ∫⁻ x, ‖gaussSlope b X x - deriv f x‖ₑ ^ 2 := by
      have hi : Integrable fun x => (gaussSlope b X x - deriv f x) ^ 2 :=
        ((gaussSlope_memLp hb X).sub hd).integrable_sq
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      simp_rw [enorm_sq]
    have hj' : Measurable fun p : (Fin n → ℝ) × ℝ =>
        ‖gaussSlope b p.1 p.2 - deriv f p.2‖ₑ ^ 2 :=
      ((gaussSlope_joint b).sub (hdm.comp measurable_snd)).eNorm.pow_const 2
    simp_rw [e1]
    rw [lintegral_lintegral_swap hj'.aemeasurable]
    refine (lintegral_mono fun x => kernel_point h.density hn (slopeKernel_cont b) hM
      (fun k => measurable_pi_apply k) hind hlaw x (deriv f x)).trans ?_
    simp_rw [smooth_slope h hb]
    have hsm : Measurable fun x => ‖(∫ y, gaussKernel b (x - y) * deriv f y) - deriv f x‖ₑ ^ 2 := by
      have h2 : Measurable fun p : ℝ × ℝ => gaussKernel b (p.1 - p.2) * deriv f p.2 :=
        ((gaussKernel_continuous b).measurable.comp (by fun_prop)).mul (hdm.comp measurable_snd)
      exact (h2.stronglyMeasurable.integral_prod_right'.measurable.sub hdm).eNorm.pow_const 2
    rw [lintegral_add_left hsm, kernel_variance h.density (slopeKernel_cont b) hM
      (slopeKernel_sq_int hb), slopeKernel_sq hb, ENNReal.ofReal_add ENNReal.toReal_nonneg
      (div_nonneg slopeConst_nonneg (by positivity)),
      ENNReal.ofReal_toReal (slopeBias_ne_top hd b),
      show slopeConst / b ^ 3 / n = slopeConst / (n * b ^ 3) by rw [div_div, mul_comm]]
    exact add_le_add (slope_bias hdm hd hb) le_rfl
  have h0 (X : Fin n → ℝ) : 0 ≤ ∫ x, (gaussSlope b X x - deriv f x) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hm : AEStronglyMeasurable (fun X : Fin n → ℝ =>
      ∫ x, (gaussSlope b X x - deriv f x) ^ 2) μ :=
    hj.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hi := hasFiniteIntegral_iff_ofReal (ae_of_all μ h0) |>.mpr
    (h1.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨⟨hm, hi⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm]
  exact ENNReal.toReal_le_of_le_ofReal
    (add_nonneg ENNReal.toReal_nonneg (div_nonneg slopeConst_nonneg (by positivity))) h1

/-- **The kernel slope is consistent** if b n → 0 and n (b n)³ → ∞. -/
theorem slope_consistent (h : LineH1 f) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hb0 : Tendsto b atTop (𝓝 0)) (hb3 : Tendsto (fun n : ℕ => n * b n ^ 3) atTop atTop) :
    Tendsto (fun n : ℕ => ∫ X, (∫ x, (gaussSlope (b n) X x - deriv f x) ^ 2)
      ∂sampleLaw n (tailLaw f)) atTop (𝓝 0) := by
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    ((slopeBias_tendsto (measurable_deriv f) (deriv_memLp h)).comp hb0)).add
    ((tendsto_const_nhds (x := slopeConst)).div_atTop hb3)
  rw [ENNReal.toReal_zero, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun X =>
    integral_nonneg fun _ => sq_nonneg _) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with n hn using (slope_risk h hn (hb n)).2

/-- n^{-1/6} is an allowed bandwidth. -/
theorem sixth_root : Tendsto (fun n : ℕ => ((n:ℝ) + 1) ^ (-(1/6):ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ) * (((n:ℝ) + 1) ^ (-(1/6):ℝ)) ^ 3) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨(tendsto_rpow_neg_atTop (by norm_num)).comp h1, ?_⟩
  have h2 : Tendsto (fun n : ℕ => ((n:ℝ) + 1) ^ (1/2:ℝ) / 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp h1).atTop_div_const two_pos
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (0:ℝ) < (n:ℝ) + 1 := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]
  have h4 : ((n:ℝ) + 1) ^ (1/2:ℝ) = ((n:ℝ) + 1) * ((n:ℝ) + 1) ^ (-(1/6) * ((3:ℕ):ℝ) : ℝ) := by
    nth_rw 2 [← Real.rpow_one ((n:ℝ) + 1)]
    rw [← Real.rpow_add h3]; norm_num
  rw [h4]
  have h5 : 0 ≤ ((n:ℝ) + 1) ^ (-(1/6) * ((3:ℕ):ℝ) : ℝ) := by positivity
  nlinarith

/-- **A complete rule on the line.** Estimate the slope by the derivative of a normal kernel
estimate, and take a near minimizer of the criterion over the fits with bins of length at most
β n n^{-1/3}. For every density in H¹(ℝ) there are β n → ∞ for which measurable rules exist, and
all such rules have the sharp constant. -/
theorem gauss_slope_sharp (h : LineH1 f) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hb0 : Tendsto b atTop (𝓝 0)) (hb3 : Tendsto (fun n : ℕ => n * b n ^ 3) atTop atTop)
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧
      (∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n, Measurable fun X => lineLoss f X (B n X)) ∧
        ∀ n ≥ 1, ∀ X, LineSlopeRat X (β n / cbrt n) (gaussSlope (b n) X) (τ n) (B n X)) ∧
      ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n, Measurable fun X => lineLoss f X (B n X)) →
        (∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw n (tailLaw f),
          LineSlopeRat X (β n / cbrt n) (gaussSlope (b n) X) (τ n) (B n X)) →
        (∀ᶠ n : ℕ in atTop, Integrable (fun X => lineLoss f X (B n X))
          (sampleLaw n (tailLaw f))) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f)) atTop (𝓝 (lineLimit f)) := by
  have hc := slope_consistent h hb hb0 hb3
  obtain ⟨β, h1, h2, h3, h4⟩ := exists_cap hc (Eventually.of_forall fun n =>
    integral_nonneg fun X => integral_nonneg fun _ => sq_nonneg _)
  refine ⟨β, h1, ?_, fun B hm hB => ?_⟩
  · have hex (n : ℕ) : ∃ B : (Fin n → ℝ) → Bins, (Measurable fun X => lineLoss f X (B X)) ∧
        (n ≥ 1 → ∀ X, LineSlopeRat X (β n / cbrt n) (gaussSlope (b n) X) (τ n) (B X)) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨fun _ => ∅, measurable_of_finite _, fun h => absurd h (by norm_num)⟩
      · have hT : 0 < cbrt n := by
          have : (0:ℝ) < n := by exact_mod_cast hn
          unfold cbrt; positivity
        obtain ⟨B, hB, hm⟩ := exists_slope_rule (gaussSlope_joint (b n))
          (gaussSlope_memLp (hb n)) (div_pos (h2 n) hT) (hτ0 n)
        exact ⟨B, hm f h.density.integrable h.density.sq, fun _ => hB⟩
    choose B hB using hex
    exact ⟨B, fun n => (hB n).1, fun n => (hB n).2⟩
  · exact line_slope_sharp_grow h (fun n X => gaussSlope_memLp (hb n) X)
      (Eventually.of_forall fun n => ae_of_all _ fun X => le_rfl)
      ((eventually_gt_atTop 0).mono fun n hn => (slope_risk h hn (hb n)).1) hτ h1 h3 h4 hm hB

end OracleCount.LineSlope
