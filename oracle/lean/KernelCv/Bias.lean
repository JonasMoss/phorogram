module

public import KernelCv.Schur
public import KernelCv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The squared bias of a symmetric kernel is o(b²)

`bias_small`: if u and its slope v are in L²(ℝ), then ∫ (k_b*u - u)² ≤ b² ρ(b) with ρ(b) → 0 as
b → 0. Symmetry turns the bias into an average of second differences of u. These are integrals of
v(x+t) - v(x-t), and translations are continuous in L². -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelCv

/-- u is square integrable with a square integrable slope v. -/
structure SlopePair (u v : ℝ → ℝ) : Prop where
  usq : MemLp u 2 volume
  meas : Measurable v
  sq : MemLp v 2 volume
  ftc : ∀ x y, u y - u x = ∫ t in x..y, v t

variable {k u v : ℝ → ℝ} {b : ℝ}

theorem SymKernel.integrable (hk : SymKernel k) : Integrable k := by
  by_contra h
  have := hk.mass
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem SymKernel.lintegral (hk : SymKernel k) : ∫⁻ x, ENNReal.ofReal (k x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hk.integrable (ae_of_all _ hk.nonneg), hk.mass,
    ENNReal.ofReal_one]

namespace SlopePair

theorem intervalIntegrable (h : SlopePair u v) (x y : ℝ) : IntervalIntegrable v volume x y :=
  ((h.sq.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem continuous (h : SlopePair u v) : Continuous u := by
  have h1 := (intervalIntegral.continuous_primitive h.intervalIntegrable 0).const_add (u 0)
  refine h1.congr fun y => ?_
  rw [← h.ftc]; ring

/-- Functions in H¹(ℝ) are bounded. -/
theorem bound (h : SlopePair u v) (x : ℝ) :
    |u x| ≤ 1 + ((∫ y, u y ^ 2) + ∫ y, v y ^ 2) / 2 := by
  have hi1 : IntervalIntegrable (fun y => |u y|) volume x (x+1) :=
    h.continuous.abs.intervalIntegrable _ _
  have hle (w : ℝ → ℝ) (hw : MemLp w 2 volume)
      (hi : IntervalIntegrable (fun y => |w y|) volume x (x+1)) :
      ∫ y in x..x+1, |w y| ≤ 1/2 + (∫ y, w y ^ 2) / 2 := by
    have h1 : ∫ y in x..x+1, |w y| ≤ ∫ y in x..x+1, (1/2 + w y ^ 2 / 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) hi
        (intervalIntegrable_const.add (hw.integrable_sq.intervalIntegrable.div_const 2)) ?_
      intro y _
      nlinarith [sq_nonneg (|w y| - 1), sq_abs (w y)]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (hw.integrable_sq.intervalIntegrable.div_const 2),
      show ∫ y in x..x+1, w y ^ 2 / 2 = (∫ y in x..x+1, w y ^ 2) / 2 from
        intervalIntegral.integral_div _ _] at h1
    have h2 : ∫ y in x..x+1, w y ^ 2 ≤ ∫ y, w y ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hw.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, one_mul] at h1
    linarith
  have h1 := hle u h.usq hi1
  have h2 := hle v h.sq (h.intervalIntegrable _ _).abs
  have h3 (y : ℝ) (hy : y ∈ Icc x (x+1)) : |u x| - ∫ t in x..x+1, |v t| ≤ |u y| := by
    have h4 : |∫ t in x..y, v t| ≤ ∫ t in x..x+1, |v t| := by
      refine (intervalIntegral.abs_integral_le_integral_abs hy.1).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        (ae_of_all _ fun _ => abs_nonneg _) (h.intervalIntegrable _ _).abs
    rw [← h.ftc] at h4
    linarith [abs_sub_abs_le_abs_sub (u x) (u y), abs_sub_comm (u x) (u y)]
  have h5 := intervalIntegral.integral_mono_on (by linarith : x ≤ x+1)
    intervalIntegrable_const hi1 h3
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, one_mul] at h5
  linarith

theorem second_diff (h : SlopePair u v) (x s : ℝ) :
    u (x + s) + u (x - s) - 2 * u x = s * ∫ θ in 0..1, (v (x + s * θ) - v (x - s * θ)) := by
  have e1 := h.ftc x (x + s)
  have e2 := h.ftc (x - s) x
  have h1 := intervalIntegral.integral_comp_add_left (a := 0) (b := s) v x
  have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := s) v x
  rw [add_zero] at h1
  rw [sub_zero] at h2
  have i1 : IntervalIntegrable (fun t => v (x + t)) volume 0 s := by
    simpa using (h.intervalIntegrable x (x + s)).comp_add_left x
  have i2 : IntervalIntegrable (fun t => v (x - t)) volume 0 s := by
    simpa using (h.intervalIntegrable x (x - s)).comp_sub_left x
  have h3 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => v (x + t) - v (x - t)) s
  rw [mul_zero, mul_one, smul_eq_mul] at h3
  rw [h3, intervalIntegral.integral_sub i1 i2, h1, h2, ← e1, ← e2]; ring

end SlopePair

/-! ### Translations in L² -/

/-- The squared distance of two opposite translates of v. -/
def gap (v : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ := ∫⁻ x, ‖v (x + t) - v (x - t)‖ₑ ^ 2

theorem gap_joint (hv : Measurable v) :
    Measurable fun p : ℝ × ℝ => ‖v (p.1 + p.2) - v (p.1 - p.2)‖ₑ ^ 2 :=
  ((hv.comp (measurable_fst.add measurable_snd)).sub
    (hv.comp (measurable_fst.sub measurable_snd))).eNorm.pow_const 2

theorem gap_meas (hv : Measurable v) : Measurable (gap v) :=
  (gap_joint hv).lintegral_prod_left'

/-- The translate of v in L². -/
def moved (hv : MemLp v 2 volume) (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right volume t) (hv.toLp v)

theorem moved_cont (hv : MemLp v 2 volume) : Continuous (moved hv) := by
  have h : Continuous fun t : ℝ => (⟨fun x => x + t, by fun_prop⟩ : C(ℝ, ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_snd.add continuous_fst)
  exact (continuous_const (y := hv.toLp v)).compMeasurePreservingLp h
    (fun t => measurePreserving_add_right volume t) (by norm_num)

theorem gap_eq (hv : MemLp v 2 volume) (t : ℝ) : gap v t = ‖moved hv t - moved hv (-t)‖ₑ ^ 2 := by
  have h1 (t : ℝ) : moved hv t =ᵐ[volume] fun x => v (x + t) :=
    (Lp.coeFn_compMeasurePreserving _ _).trans
      ((measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp hv.coeFn_toLp)
  rw [Lp.eNorm_def, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (p := 2)
    (f := ⇑(moved hv t - moved hv (-t))) (by norm_num)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at this ⊢
  rw [this (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (moved hv t) (moved hv (-t)), h1 t, h1 (-t)] with x h2 h3 h4
  rw [h2, Pi.sub_apply, h3, h4, ← sub_eq_add_neg]

theorem gap_tendsto (hv : MemLp v 2 volume) : Tendsto (gap v) (𝓝 0) (𝓝 0) := by
  have h : Continuous fun t => ‖moved hv t - moved hv (-t)‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp
      ((moved_cont hv).sub ((moved_cont hv).comp continuous_neg)).eNorm
  have h1 := h.tendsto 0
  simp only [neg_zero, sub_self, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h1
  exact h1.congr fun t => (gap_eq hv t).symm

theorem gap_le (hv : MemLp v 2 volume) (t : ℝ) : gap v t ≤ (2 * ‖hv.toLp v‖ₑ) ^ 2 := by
  have h1 (t : ℝ) : ‖moved hv t‖ₑ = ‖hv.toLp v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, moved, Lp.norm_compMeasurePreserving]
  rw [gap_eq hv]
  gcongr
  refine (eNorm_sub_le).trans_eq ?_
  rw [h1, h1, two_mul]

/-! ### The bias -/

/-- The bound for the squared bias, divided by b². -/
def biasRate (k v : ℝ → ℝ) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (z ^ 2 * k z) * ∫⁻ θ in Ioc (0:ℝ) 1, gap v (b * z * θ)

theorem biasRate_inner_le (hv : MemLp v 2 volume) (c : ℝ) :
    ∫⁻ θ in Ioc (0:ℝ) 1, gap v (c * θ) ≤ (2 * ‖hv.toLp v‖ₑ) ^ 2 := by
  refine (lintegral_mono fun θ => gap_le hv _).trans_eq ?_
  simp

theorem gap_bound_ne_top (hv : MemLp v 2 volume) : (2 * ‖hv.toLp v‖ₑ) ^ 2 ≠ ∞ :=
  ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) eNorm_ne_top)

theorem weight_meas (hk : SymKernel k) : Measurable fun z => ENNReal.ofReal (z ^ 2 * k z) :=
  ((measurable_id.pow_const 2).mul hk.meas).ennreal_ofReal

theorem biasRate_dom (hk : SymKernel k) (hv : MemLp v 2 volume) :
    ∫⁻ z, ENNReal.ofReal (z ^ 2 * k z) * (2 * ‖hv.toLp v‖ₑ) ^ 2 ≠ ∞ := by
  rw [lintegral_mul_const _ (weight_meas hk)]
  refine ENNReal.mul_ne_top ?_ (gap_bound_ne_top hv)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z =>
    mul_nonneg (sq_nonneg _) (hk.nonneg _))).mp hk.moment.2 |>.ne

theorem biasRate_ne_top (hk : SymKernel k) (hv : MemLp v 2 volume) (b : ℝ) :
    biasRate k v b ≠ ∞ :=
  ne_top_of_le_ne_top (biasRate_dom hk hv)
    (lintegral_mono fun _ => mul_le_mul_right (biasRate_inner_le hv _) _)

theorem inner_meas (hm : Measurable v) (b : ℝ) :
    Measurable fun z : ℝ => ∫⁻ θ in Ioc (0:ℝ) 1, gap v (b * z * θ) := by
  have : Measurable fun q : ℝ × ℝ => gap v (b * q.1 * q.2) :=
    (gap_meas hm).comp (by fun_prop : Measurable fun q : ℝ × ℝ => b * q.1 * q.2)
  exact this.lintegral_prod_right'

theorem inner_tendsto (hm : Measurable v) (hv : MemLp v 2 volume) (z : ℝ) :
    Tendsto (fun b => ∫⁻ θ in Ioc (0:ℝ) 1, gap v (b * z * θ)) (𝓝 0) (𝓝 0) := by
  have h0 : ∫⁻ _ in Ioc (0:ℝ) 1, (2 * ‖hv.toLp v‖ₑ) ^ 2 ≠ ∞ := by
    simpa using gap_bound_ne_top hv
  have h1 (θ : ℝ) : Tendsto (fun b : ℝ => gap v (b * z * θ)) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun b : ℝ => b * z * θ := by fun_prop
    have h3 := h2.tendsto 0
    simp only [zero_mul] at h3
    exact (gap_tendsto hv).comp h3
  have := tendsto_lintegral_filter_of_dominated_convergence _
    (Eventually.of_forall fun b => (gap_meas hm).comp (by fun_prop : Measurable (b * z * ·)))
    (Eventually.of_forall fun b => ae_of_all _ fun θ => gap_le hv (b * z * θ))
    h0 (ae_of_all _ h1)
  rwa [lintegral_zero] at this

/-- **The rate tends to 0.** -/
theorem biasRate_tendsto (hk : SymKernel k) (hm : Measurable v) (hv : MemLp v 2 volume) :
    Tendsto (biasRate k v) (𝓝 0) (𝓝 0) := by
  have h1 (z : ℝ) : Tendsto (fun b => ENNReal.ofReal (z ^ 2 * k z) *
      ∫⁻ θ in Ioc (0:ℝ) 1, gap v (b * z * θ)) (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (z ^ 2 * k z))
      (inner_tendsto hm hv z) (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  have h2 (b : ℝ) : Measurable fun z => ENNReal.ofReal (z ^ 2 * k z) *
      ∫⁻ θ in Ioc (0:ℝ) 1, gap v (b * z * θ) :=
    Measurable.mul (weight_meas hk) (inner_meas hm b)
  have h3 (b z : ℝ) : ENNReal.ofReal (z ^ 2 * k z) * ∫⁻ θ in Ioc (0:ℝ) 1, gap v (b * z * θ) ≤
      ENNReal.ofReal (z ^ 2 * k z) * (2 * ‖hv.toLp v‖ₑ) ^ 2 :=
    mul_le_mul_right (biasRate_inner_le hv (b * z)) _
  have := tendsto_lintegral_filter_of_dominated_convergence _ (Eventually.of_forall h2)
    (Eventually.of_forall fun b => ae_of_all _ (h3 b)) (biasRate_dom hk hv) (ae_of_all _ h1)
  rw [lintegral_zero] at this
  exact this

/-- The smoothed function as an average over the kernel. -/
theorem scaled_integral (hk : SymKernel k) (hb : 0 < b) (u : ℝ → ℝ) (x : ℝ) :
    ∫ t, scaled k b x t * u t = ∫ z, k z * u (x + b * z) := by
  have h1 := integral_add_left_eq_self (μ := volume) (fun t => scaled k b x t * u t) x
  have h2 := Measure.integral_comp_mul_left (fun t => scaled k b x (x + t) * u (x + t)) b
  rw [h1, abs_of_pos (inv_pos.mpr hb), smul_eq_mul] at h2
  rw [← mul_right_inj' (inv_pos.mpr hb).ne', ← h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e : (x - (x + b * z)) / b = -z := by field_simp; ring
  simp only [scaled, e, hk.even]
  ring

theorem kernel_mul_integrable (hk : SymKernel k) (h : SlopePair u v) (x b : ℝ) :
    Integrable fun z => k z * u (x + b * z) :=
  hk.integrable.mul_bdd (c := 1 + ((∫ y, u y ^ 2) + ∫ y, v y ^ 2) / 2)
    (h.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun z => h.bound _)

/-- Twice the bias is an average of second differences. -/
theorem bias_eq_second (hk : SymKernel k) (h : SlopePair u v) (hb : 0 < b) (x : ℝ) :
    2 * ((∫ t, scaled k b x t * u t) - u x) =
      ∫ z, k z * (u (x + b * z) + u (x - b * z) - 2 * u x) := by
  have e1 : ∫ z, k z * u (x - b * z) = ∫ z, k z * u (x + b * z) := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hk.even]; congr 2; ring
  have i1 := kernel_mul_integrable hk h x b
  have i2 : Integrable fun z => k z * u (x - b * z) := by
    refine (kernel_mul_integrable hk h x (-b)).congr (ae_of_all _ fun z => ?_)
    simp only; congr 2; ring
  have i3 : Integrable fun z => k z * (2 * u x) := hk.integrable.mul_const _
  have e2 : (fun z => k z * (u (x + b * z) + u (x - b * z) - 2 * u x)) =
      fun z => (k z * u (x + b * z) + k z * u (x - b * z)) - k z * (2 * u x) := by
    funext z; ring
  have e3 := integral_sub (i1.add i2) i3
  simp only [Pi.add_apply] at e3
  rw [e2, e3, integral_add i1 i2, e1, integral_mul_const, hk.mass,
    scaled_integral hk hb]
  ring

/-- The bias at one point. -/
theorem bias_point (hk : SymKernel k) (h : SlopePair u v) (hb : 0 < b) (x : ℝ) :
    ‖(∫ t, scaled k b x t * u t) - u x‖ₑ ^ 2 ≤ ENNReal.ofReal (b ^ 2) *
      ∫⁻ z, ENNReal.ofReal (z ^ 2 * k z) *
        ∫⁻ θ in Ioc (0:ℝ) 1, ‖v (x + b * z * θ) - v (x - b * z * θ)‖ₑ ^ 2 := by
  have hd (s : ℝ) : ‖u (x + s) + u (x - s) - 2 * u x‖ₑ ^ 2 ≤ ENNReal.ofReal (s ^ 2) *
      ∫⁻ θ in Ioc (0:ℝ) 1, ‖v (x + s * θ) - v (x - s * θ)‖ₑ ^ 2 := by
    rw [h.second_diff, eNorm_mul, mul_pow, enorm_sq,
      intervalIntegral.integral_of_le zero_le_one]
    gcongr
    have hm : Measurable fun θ => v (x + s * θ) - v (x - s * θ) :=
      (h.meas.comp (by fun_prop)).sub (h.meas.comp (by fun_prop))
    have h1 := lintegral_sq_le (volume.restrict (Ioc (0:ℝ) 1)) hm.eNorm.aemeasurable
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul] at h1
    refine le_trans ?_ h1
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  have hc := h.continuous
  have h1 : ‖(∫ t, scaled k b x t * u t) - u x‖ₑ ≤
      ‖2 * ((∫ t, scaled k b x t * u t) - u x)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_num
    linarith [abs_nonneg ((∫ t, scaled k b x t * u t) - u x)]
  refine (pow_le_pow_left₀ zero_le h1 2).trans ?_
  rw [bias_eq_second hk h hb]
  have hm : Measurable fun z => u (x + b * z) + u (x - b * z) - 2 * u x :=
    (Continuous.measurable (by fun_prop))
  have h2 : ‖∫ z, k z * (u (x + b * z) + u (x - b * z) - 2 * u x)‖ₑ ^ 2 ≤
      ∫⁻ z, ENNReal.ofReal (k z) * ‖u (x + b * z) + u (x - b * z) - 2 * u x‖ₑ ^ 2 := by
    refine le_trans ?_ (lintegral_weight_sq hk.meas.ennreal_ofReal hm.eNorm hk.lintegral.le)
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z => ?_)
    rw [eNorm_mul, Real.eNorm_eq_ofReal (hk.nonneg z)]
  refine h2.trans ?_
  rw [← lintegral_const_mul']
  swap
  · exact ENNReal.ofReal_ne_top
  refine lintegral_mono fun z => ?_
  refine (mul_le_mul_right (hd (b * z)) _).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (hk.nonneg z),
    ← ENNReal.ofReal_mul (sq_nonneg b)]
  congr 2; ring

/-- **The squared bias.** -/
theorem bias_lintegral (hk : SymKernel k) (h : SlopePair u v) (hb : 0 < b) :
    ∫⁻ x, ‖(∫ t, scaled k b x t * u t) - u x‖ₑ ^ 2 ≤
      ENNReal.ofReal (b ^ 2) * biasRate k v b := by
  refine (lintegral_mono fun x => bias_point hk h hb x).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  have hj : Measurable fun q : (ℝ × ℝ) × ℝ =>
      ‖v (q.1.1 + b * q.1.2 * q.2) - v (q.1.1 - b * q.1.2 * q.2)‖ₑ ^ 2 :=
    ((h.meas.comp (by fun_prop)).sub (h.meas.comp (by fun_prop))).eNorm.pow_const 2
  have hj1 : Measurable fun q : ℝ × ℝ => ∫⁻ θ in Ioc (0:ℝ) 1,
      ‖v (q.1 + b * q.2 * θ) - v (q.1 - b * q.2 * θ)‖ₑ ^ 2 := hj.lintegral_prod_right'
  rw [lintegral_lintegral_swap (((weight_meas hk).comp measurable_snd).mul hj1).aemeasurable]
  refine lintegral_mono fun z => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  have hj2 : Measurable fun q : ℝ × ℝ =>
      ‖v (q.1 + b * z * q.2) - v (q.1 - b * z * q.2)‖ₑ ^ 2 :=
    ((h.meas.comp (by fun_prop)).sub (h.meas.comp (by fun_prop))).eNorm.pow_const 2
  rw [lintegral_lintegral_swap hj2.aemeasurable]
  exact le_rfl

/-- **Bias o(b²).** -/
theorem bias_small (hk : SymKernel k) (h : SlopePair u v) : ∃ ρ : ℝ → ℝ, (∀ b, 0 ≤ ρ b) ∧
    Tendsto ρ (𝓝 0) (𝓝 0) ∧ ∀ b, 0 < b →
      ∫⁻ x, ENNReal.ofReal (((∫ t, scaled k b x t * u t) - u x) ^ 2) ≤
        ENNReal.ofReal (b ^ 2 * ρ b) := by
  refine ⟨fun b => (biasRate k v b).toReal, fun b => ENNReal.toReal_nonneg, ?_, fun b hb => ?_⟩
  · exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (biasRate_tendsto hk h.meas h.sq)
  · simp_rw [← enorm_sq]
    refine (bias_lintegral hk h hb).trans_eq ?_
    rw [ENNReal.ofReal_mul (sq_nonneg b), ENNReal.ofReal_toReal (biasRate_ne_top hk h.sq b)]

end OracleCount.KernelCv
