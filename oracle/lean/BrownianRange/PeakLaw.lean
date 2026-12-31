module

public import BrownianRange.Peak
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # The law of 2Uτ for drift one, and two of its moments

`peakLaw` is the law of 2Uτ, where U is the maximum of W_s - s and τ its time. For drift d the variable
is divided by d³. The product of the moments of orders 1/3 and 2/3 is 3/7. -/

open MeasureTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener)

variable {d d' c p : ℝ}

/-- The law of 2Uτ. -/
def peakLaw : Measure ℝ :=
  (((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))).withDensity
    fun q : ℝ × ℝ => ENNReal.ofReal (2*dens 1 q.1 q.2)).map fun q => 2*q.1*q.2

instance : SFinite peakLaw := by unfold peakLaw; infer_instance

private theorem wt_meas : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (2*dens 1 q.1 q.2) :=
  ENNReal.measurable_ofReal.comp ((dens_meas 1).const_mul 2)

theorem peakLaw_int {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ z, φ z ∂peakLaw =
    ∫⁻ m in Ioi (0:ℝ), ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (2*dens 1 m s) * φ (2*m*s) := by
  have hm : Measurable fun q : ℝ × ℝ => 2*q.1*q.2 := by fun_prop
  rw [peakLaw, lintegral_map hφ hm, lintegral_withDensity_eq_lintegral_mul _ wt_meas
      (g := fun q : ℝ × ℝ => φ (2*q.1*q.2)) (hφ.comp hm),
    lintegral_prod _ (wt_meas.mul (show Measurable fun q : ℝ × ℝ => φ (2*q.1*q.2) from hφ.comp hm)).aemeasurable]
  rfl

private theorem scale {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0:ℝ), g x = ENNReal.ofReal a * ∫⁻ x in Ioi (0:ℝ), g (a*x) := by
  have hi : (fun x : ℝ => a*x) '' Ioi 0 = Ioi 0 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact mul_pos ha hx
    · intro hy; exact ⟨y/a, div_pos hy ha, by field_simp⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0:ℝ)) (f := fun x => a*x)
    (f' := fun _ => a) measurableSet_Ioi (fun x _ => ((hasDerivAt_id x).const_mul a).hasDerivWithinAt.congr_deriv
      (by simp)) (fun x _ y _ h => mul_left_cancel₀ ha.ne' h) g
  rw [hi] at h
  rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, abs_of_pos ha]

private theorem dens_scale (hd : 0 < d) {m s : ℝ} (hs : 0 < s) :
    2*d * ((1/d) * ((1/d^2) * dens d (1/d*m) (1/d^2*s))) = 2*dens 1 m s := by
  have h1 : (1/d^2*s)^(-(3/2:ℝ)) = d^3 * s^(-(3/2:ℝ)) := by
    rw [Real.mul_rpow (by positivity) hs.le, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg
      (by positivity), neg_neg, ← Real.rpow_natCast_mul hd.le]
    norm_num
  have h2 : (1/d*m + d*(1/d^2*s))^2/(2*(1/d^2*s)) = (m+1*s)^2/(2*s) := by field_simp
  rw [dens, dens, h1, h2]
  field_simp

/-- The change of scale. -/
theorem layer_scale (hd : 0 < d) (c : ℝ) : ENNReal.ofReal (2*d) * ∫⁻ m in Ioi (0:ℝ), layer d c m =
    ∫⁻ z, trim c (z/d^3) ∂peakLaw := by
  rw [peakLaw_int (φ := fun z => trim c (z/d^3)) ((trim_cont c).measurable.comp (by fun_prop)), scale (a := 1/d) (by positivity),
    ← mul_assoc, ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun m hm => ?_
  have hm : 0 < m := hm
  rw [layer, scale (a := 1/d^2) (by positivity), ← mul_assoc, ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs : 0 < s := hs
  have h1 := dens_nonneg (m := 1/d*m) (by positivity) d (1/d^2*s) (by positivity)
  rw [← dens_scale hd hs, show 2*(1/d*m)*(1/d^2*s) = 2*m*s/d^3 by field_simp, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- **The decrease of the squared maximum**, in terms of the law for drift one. -/
theorem peak_le (hd : 0 < d) (hdd : d < d') (hc : 0 ≤ c) :
    ∫⁻ W, trim c ((up d W^2 - up d' W^2)/(d'-d)) ∂wiener ≤ ∫⁻ z, trim c (z/d^3) ∂peakLaw :=
  (peak_mean hd hdd hc).trans_eq (layer_scale hd c)

/-! ### Moments -/

private def gam (p : ℝ) : ℝ := 2^(p+1)/√(2*π) * (2^(2*p+3/2) * Real.Gamma (2*p+3/2))

private theorem inner_gam (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s * (2*dens 1 (s*x) s) * (2*(s*x)*s)^p) =
      ENNReal.ofReal (gam p) * ENNReal.ofReal (x^(p+1) * (1+x)^(-(4*p+3))) := by
  have hg : 0 ≤ gam p := by
    have := (Real.Gamma_pos_of_pos (show 0 < 2*p+3/2 by positivity)).le
    unfold gam; positivity
  have h1x : 0 < 1+x := by positivity
  have e (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : s * (2*dens 1 (s*x) s) * (2*(s*x)*s)^p =
      2^(p+1)/√(2*π)*x^(p+1) * (s^((2*p+3/2)-1) * exp (-((1+x)^2/2*s))) := by
    have hs : 0 < s := hs
    have a1 : (s*x+1*s)^2/(2*s) = (1+x)^2/2*s := by field_simp; ring
    have a2 : (2*(s*x)*s)^p = 2^p*x^p*s^(2*p) := by
      rw [show 2*(s*x)*s = 2*x*s^2 by ring, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hx.le, ← Real.rpow_natCast_mul hs.le]; norm_num
    have a3 : s^((2*p+3/2)-1) = s*s*s^(2*p)*s^(-(3/2:ℝ)) := by
      rw [show s*s = s^(2:ℝ) by rw [Real.rpow_two]; ring, ← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1; ring
    rw [dens, a1, a2, a3, Real.rpow_add_one two_ne_zero, Real.rpow_add_one hx.ne']
    ring
  have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2*p+3/2) (r := (1+x)^2/2) (by positivity)
    (by positivity)
  have hv : (1/((1+x)^2/2))^(2*p+3/2) = 2^(2*p+3/2) * (1+x)^(-(4*p+3)) := by
    rw [one_div_div, Real.div_rpow two_pos.le (by positivity), ← Real.rpow_natCast_mul h1x.le,
      Real.rpow_neg h1x.le, div_eq_mul_inv]
    congr 3; push_cast; ring
  have hG := Real.Gamma_pos_of_pos (show 0 < 2*p+3/2 by positivity)
  rw [← ENNReal.ofReal_mul hg, setLIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [e s hs],
    ← ofReal_integral_eq_lintegral_ofReal, integral_const_mul, hI, hv]
  · congr 1; rw [gam]; ring
  · refine Integrable.const_mul (not_imp_comm.1 integral_undef ?_) _
    rw [hI]; positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs : 0 < s := hs
    positivity

theorem peak_moment (hp : 0 < p) : ∫⁻ z, ENNReal.ofReal (z^p) ∂peakLaw =
    ENNReal.ofReal (2^(p+1)/√(2*π) * (2^(2*p+3/2) * Real.Gamma (2*p+3/2))) *
      ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (x^(p+1) * (1+x)^(-(4*p+3))) := by
  have hφ : Measurable fun z : ℝ => ENNReal.ofReal (z^p) := by fun_prop
  have hF : Measurable (Function.uncurry fun m s : ℝ =>
      ENNReal.ofReal (2*dens 1 m s) * ENNReal.ofReal ((2*m*s)^p)) :=
    wt_meas.mul (hφ.comp (show Measurable fun q : ℝ × ℝ => 2*q.1*q.2 by fun_prop))
  have hG : Measurable (Function.uncurry fun s x : ℝ =>
      ENNReal.ofReal (s * (2*dens 1 (s*x) s) * (2*(s*x)*s)^p)) := by
    unfold dens Function.uncurry; fun_prop
  rw [peakLaw_int hφ, lintegral_lintegral_swap hF.aemeasurable]
  calc _ = ∫⁻ s in Ioi (0:ℝ), ∫⁻ x in Ioi (0:ℝ),
        ENNReal.ofReal (s * (2*dens 1 (s*x) s) * (2*(s*x)*s)^p) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hs : 0 < s := hs
        rw [scale hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx : 0 < x := hx
        have h1 := dens_nonneg (m := s*x) (by positivity) 1 s hs.le
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hs.le, ← mul_assoc]
    _ = ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (gam p) * ENNReal.ofReal (x^(p+1) * (1+x)^(-(4*p+3))) := by
        rw [lintegral_lintegral_swap hG.aemeasurable]
        exact setLIntegral_congr_fun measurableSet_Ioi fun x hx => inner_gam hp hx
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top


/-! ### The two moments that are needed -/

private theorem ioi_int {F f : ℝ → ℝ} {l : ℝ} (hc : ContinuousWithinAt F (Ici 0) 0) (h0 : F 0 = 0)
    (hF : ∀ x ∈ Ioi (0:ℝ), HasDerivAt F (f x) x) (hf : ∀ x ∈ Ioi (0:ℝ), 0 ≤ f x)
    (hl : Tendsto F atTop (𝓝 l)) : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (f x) = ENNReal.ofReal l := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg hc hF hf hl)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hf x hx),
    integral_Ioi_of_hasDerivAt_of_nonneg hc hF hf hl, h0, sub_zero]

private def ratio (x : ℝ) : ℝ := x/(1+x)

private theorem ratio_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt ratio (1/(1+x)^2) x := by
  refine ((hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) (by simp; positivity)).congr_deriv ?_
  simp only [id]; ring

private theorem ratio_top : Tendsto ratio atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 - (1+x)⁻¹) atTop (𝓝 (1-0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold ratio; field_simp; ring

private theorem ratio_zero : ContinuousWithinAt ratio (Ici 0) 0 := by
  unfold ratio
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := norm_num))

private theorem ratio_pow {x : ℝ} (hx : 0 < x) (q : ℝ) : ratio x^q = x^q * (1+x)^(-q) := by
  rw [ratio, Real.div_rpow hx.le (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]

theorem beta_one : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (x^((1/3:ℝ)+1) * (1+x)^(-(4*(1/3:ℝ)+3))) =
    ENNReal.ofReal (9/70) := by
  have hc (q : ℝ) (hq : 0 ≤ q) : Continuous fun y : ℝ => y^q := Real.continuous_rpow_const hq
  let G : ℝ → ℝ := fun y => 3/7*y^(7/3:ℝ) - 3/10*y^(10/3:ℝ)
  have hG : Continuous G := ((hc _ (by norm_num)).const_mul _).sub ((hc _ (by norm_num)).const_mul _)
  refine ioi_int (F := fun x => G (ratio x)) (hG.continuousAt.comp_continuousWithinAt ratio_zero)
    (by simp [G, ratio]) (fun x hx => ?_) (fun x hx => ?_) ?_
  · have hx : 0 < x := hx
    have h1x : 0 < 1+x := by positivity
    have hr : ratio x ≠ 0 := (div_pos hx h1x).ne'
    have h1 := (((hasDerivAt_rpow_const (p := 7/3) (Or.inl hr)).const_mul (3/7)).sub
      ((hasDerivAt_rpow_const (p := 10/3) (Or.inl hr)).const_mul (3/10))).comp x (ratio_deriv hx)
    refine h1.congr_deriv ?_
    rw [show (7/3:ℝ)-1 = 4/3 by norm_num, show (10/3:ℝ)-1 = 4/3+1 by norm_num, Real.rpow_add_one hr,
      ratio_pow hx, show -(4*(1/3:ℝ)+3) = -(4/3) + (-(3:ℕ)) by norm_num, Real.rpow_add h1x,
      Real.rpow_neg h1x.le (3:ℕ), Real.rpow_natCast, show (1/3:ℝ)+1 = 4/3 by norm_num, ratio]
    field_simp; ring
  · have hx : 0 < x := hx
    positivity
  · have := (hG.tendsto 1).comp ratio_top
    have e : G 1 = 9/70 := by simp only [G, Real.one_rpow]; norm_num
    rw [e] at this; exact this

theorem beta_two : ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (x^((2/3:ℝ)+1) * (1+x)^(-(4*(2/3:ℝ)+3))) =
    ENNReal.ofReal (27/616) := by
  have hc (q : ℝ) (hq : 0 ≤ q) : Continuous fun y : ℝ => y^q := Real.continuous_rpow_const hq
  let G : ℝ → ℝ := fun y => 3/8*y^(8/3:ℝ) - 6/11*y^(11/3:ℝ) + 3/14*y^(14/3:ℝ)
  have hG : Continuous G := (((hc _ (by norm_num)).const_mul _).sub
    ((hc _ (by norm_num)).const_mul _)).add ((hc _ (by norm_num)).const_mul _)
  refine ioi_int (F := fun x => G (ratio x)) (hG.continuousAt.comp_continuousWithinAt ratio_zero)
    (by simp [G, ratio]) (fun x hx => ?_) (fun x hx => ?_) ?_
  · have hx : 0 < x := hx
    have h1x : 0 < 1+x := by positivity
    have hr : ratio x ≠ 0 := (div_pos hx h1x).ne'
    have h1 := ((((hasDerivAt_rpow_const (p := 8/3) (Or.inl hr)).const_mul (3/8)).sub
      ((hasDerivAt_rpow_const (p := 11/3) (Or.inl hr)).const_mul (6/11))).add
      ((hasDerivAt_rpow_const (p := 14/3) (Or.inl hr)).const_mul (3/14))).comp x (ratio_deriv hx)
    refine h1.congr_deriv ?_
    rw [show (8/3:ℝ)-1 = 5/3 by norm_num, show (11/3:ℝ)-1 = 5/3+1 by norm_num,
      show (14/3:ℝ)-1 = 5/3+1+1 by norm_num, Real.rpow_add_one hr (5/3+1), Real.rpow_add_one hr,
      ratio_pow hx, show -(4*(2/3:ℝ)+3) = -(5/3) + (-(4:ℕ)) by norm_num, Real.rpow_add h1x,
      Real.rpow_neg h1x.le (4:ℕ), Real.rpow_natCast, show (2/3:ℝ)+1 = 5/3 by norm_num, ratio]
    field_simp; ring
  · have hx : 0 < x := hx
    positivity
  · have := (hG.tendsto 1).comp ratio_top
    have e : G 1 = 27/616 := by simp only [G, Real.one_rpow]; norm_num
    rw [e] at this; exact this

/-- E Z^{1/3} E Z^{2/3} = 3/7. -/
theorem peak_product : (∫⁻ z, ENNReal.ofReal (z^(1/3:ℝ)) ∂peakLaw) *
    (∫⁻ z, ENNReal.ofReal (z^(2/3:ℝ)) ∂peakLaw) = ENNReal.ofReal (3/7) := by
  have g1 : Real.Gamma (2*(1/3)+3/2) = 7/36 * Real.Gamma (1/6) := by
    rw [show (2*(1/3)+3/2:ℝ) = 1/6+1+1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num)]; ring
  have g2 : Real.Gamma (2*(2/3)+3/2) = 55/36 * Real.Gamma (5/6) := by
    rw [show (2*(2/3)+3/2:ℝ) = 5/6+1+1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num)]; ring
  have g3 := Real.Gamma_mul_Gamma_one_sub (1/6)
  rw [show (1:ℝ) - 1/6 = 5/6 by norm_num, show π * (1/6) = π/6 by ring, Real.sin_pi_div_six] at g3
  have p1 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/6 by norm_num)
  have p2 := Real.Gamma_pos_of_pos (show (0:ℝ) < 5/6 by norm_num)
  have hp : (2:ℝ)^((1/3:ℝ)+1) * 2^(2*(1/3:ℝ)+3/2) * (2^((2/3:ℝ)+1) * 2^(2*(2/3:ℝ)+3/2)) = 256 := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    norm_num
  have hs : √(2*π)*√(2*π) = 2*π := Real.mul_self_sqrt (by positivity)
  have hs0 : 0 < √(2*π) := by positivity
  rw [peak_moment (by norm_num), peak_moment (by norm_num), beta_one, beta_two, g1, g2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc _ = ((2:ℝ)^((1/3:ℝ)+1) * 2^(2*(1/3:ℝ)+3/2) * (2^((2/3:ℝ)+1) * 2^(2*(2/3:ℝ)+3/2))) *
        (Real.Gamma (1/6) * Real.Gamma (5/6)) / (√(2*π)*√(2*π)) * (7/36*(55/36)*(9/70)*(27/616)) := by
        field_simp
    _ = 3/7 := by rw [hp, g3, hs]; field_simp; norm_num

end OracleCount.BrownianRange
