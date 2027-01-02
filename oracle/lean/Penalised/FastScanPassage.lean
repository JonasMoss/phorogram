module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Gaussian first-passage kernels for the minimum decomposition. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanPassage
open MeasureTheory ProbabilityTheory Filter Topology Real Set

def phi (t x : ℝ) := (√(2*π)*√t)⁻¹ * exp (-x^2/(2*t))
def first (t x : ℝ) := x/t * phi t x
def killed (t a b : ℝ) := phi t (b-a) - phi t (b+a)

variable {t a b s : ℝ}

theorem phi_eq (ht : 0 < t) :
    phi t = gaussianPDFReal 0 t.toNNReal := by
  ext x
  simp [phi,gaussianPDFReal_def,Real.coe_toNNReal _ ht.le,Real.sqrt_mul (by positivity : 0 ≤ 2*π)]

theorem phi_pos (ht : 0 < t) (x : ℝ) : 0 < phi t x := by
  unfold phi
  positivity

theorem phi_int (ht : 0 < t) : Integrable (phi t) := by
  rw [phi_eq ht]
  exact integrable_gaussianPDFReal ..

theorem phi_mass (ht : 0 < t) : (∫ x, phi t x) = 1 := by
  rw [phi_eq ht, integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.mpr ht).ne']

def cdf (t x : ℝ) := (∫ u in Iic (0:ℝ), phi t u) + ∫ u in (0:ℝ)..x, phi t u

theorem cdf_deriv (t x : ℝ) : HasDerivAt (cdf t) (phi t x) x := by
  have hc : Continuous (phi t) := by unfold phi; fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

theorem cdf_top (ht : 0 < t) : Tendsto (cdf t) atTop (𝓝 1) := by
  have he := integral_add_compl (measurableSet_Iic (a := (0:ℝ))) (phi_int ht)
  rw [compl_Iic,phi_mass ht] at he
  rw [← he]
  exact (intervalIntegral_tendsto_integral_Ioi 0 (phi_int ht).integrableOn tendsto_id).const_add _

theorem cdf_bot (ht : 0 < t) : Tendsto (cdf t) atBot (𝓝 0) := by
  have h := (intervalIntegral_tendsto_integral_Iic 0 (phi_int ht).integrableOn
    (tendsto_id (α := ℝ) (x := atBot))).const_sub (∫ u in Iic 0, phi t u)
  rw [sub_self] at h
  exact h.congr fun x => by simp only [cdf,id_eq,intervalIntegral.integral_symm x 0,sub_eq_add_neg]

theorem phi_deriv (t : ℝ) (x : ℝ) : HasDerivAt (phi t) (-first t x) x := by
  have h := (((hasDerivAt_id' x).pow 2).neg.div_const (2*t)).exp.const_mul (√(2*π)*√t)⁻¹
  unfold first phi
  convert h using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  push_cast
  ring

theorem barrier_deriv (t : ℝ) (a b m : ℝ) :
    HasDerivAt (fun u => killed t (a-u) (b-u)) (-2 * first t (a+b-2*m)) m := by
  have he : (fun u => killed t (a-u) (b-u)) =
      fun u => phi t (b-a) - phi t (a+b-2*u) := by
    funext u
    unfold killed
    rw [show b-u-(a-u) = b-a by ring,show b-u+(a-u) = a+b-2*u by ring]
  rw [he]
  have h := ((phi_deriv t (a+b-2*m)).comp m
    (((hasDerivAt_id' m).const_mul 2).const_sub (a+b))).const_sub (phi t (b-a))
  convert h using 1 <;> try rfl
  ring

def arg (t a b s : ℝ) := (b*s - a*(t-s))/(√s * √(t-s))

theorem arg_deriv (hs : s ∈ Ioo 0 t) (a b : ℝ) :
    HasDerivAt (arg t a b) (t * (b*s + a*(t-s)) / (2*(√s * √(t-s))^3)) s := by
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  have h := hasDerivAt_id' s
  have h' := h.const_sub t
  have he := ((h.const_mul b).sub (h'.const_mul a)).div
    ((h.sqrt hp.ne').mul (h'.sqrt hq.ne')) (by change √s*√(t-s) ≠ 0; positivity)
  unfold arg
  convert he using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  field_simp
  simp only [sq_sqrt hp.le,sq_sqrt hq.le]
  ring

theorem density_product (hs : s ∈ Ioo 0 t) (a b : ℝ) :
    phi t (a+b) * phi t (arg t a b s) =
      (√s*√(t-s)/t) * (phi s a * phi (t-s) b) := by
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  have ht := hp.trans hs.2
  have he : -(a+b)^2/(2*t) + -(arg t a b s)^2/(2*t) =
      -a^2/(2*s) + -b^2/(2*(t-s)) := by
    rw [arg,div_pow,mul_pow,sq_sqrt hp.le,sq_sqrt hq.le]
    field_simp
    ring
  unfold phi
  rw [mul_mul_mul_comm,mul_mul_mul_comm (√(2*π)*√s)⁻¹,← exp_add,← exp_add,he]
  field_simp
  rw [sq_sqrt ht.le]


def term (t a b s : ℝ) := first t (a+b) * cdf t (arg t a b s)

theorem term_deriv (hs : s ∈ Ioo 0 t) (a b : ℝ) :
    HasDerivAt (term t a b)
      ((a+b)*(b*s+a*(t-s))/(2*t*s*(t-s)) * (phi s a*phi (t-s) b)) s := by
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  have ht := hp.trans hs.2
  have he := ((cdf_deriv t (arg t a b s)).comp s (arg_deriv hs a b)).const_mul (first t (a+b))
  unfold term
  convert he using 1
  · rfl
  rw [first,mul_assoc ((a+b)/t),← mul_assoc (phi t (a+b)),density_product hs]
  field_simp
  simp only [sq_sqrt hp.le,sq_sqrt hq.le]
  ring

theorem primitive (hs : s ∈ Ioo 0 t) (a b : ℝ) :
    HasDerivAt (fun u => term t a b u - term t (-a) b u)
      (first s a * first (t-s) b) s := by
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  have ht := hp.trans hs.2
  convert (term_deriv hs a b).sub (term_deriv hs (-a) b) using 1
  have he : phi s (-a) = phi s a := by simp [phi]
  rw [he,first,first]
  field_simp
  ring


private theorem denom_start (ht : 0 < t) :
    Tendsto (fun s => √s * √(t-s)) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using (show Continuous (fun s => √s * √(t-s)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs hs'
  exact mul_pos (sqrt_pos.mpr hs) (sqrt_pos.mpr (sub_pos.mpr hs'))

private theorem denom_end (ht : 0 < t) :
    Tendsto (fun s => √s * √(t-s)) (𝓝[<] t) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using (show Continuous (fun s => √s * √(t-s)) by fun_prop).continuousWithinAt
      (x := t) (s := Iio t) |>.tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with s hs hs'
  exact mul_pos (sqrt_pos.mpr hs') (sqrt_pos.mpr (sub_pos.mpr hs))

theorem start_limit (ht : 0 < t) (ha : 0 < a) (b : ℝ) :
    Tendsto (fun s => term t a b s - term t (-a) b s) (𝓝[>] 0)
      (𝓝 (0-first t (-a+b))) := by
  have h (u : ℝ) : Tendsto (fun s => b*s-u*(t-s)) (𝓝[>] 0) (𝓝 (-(u*t))) := by
    simpa using (show Continuous (fun s => b*s-u*(t-s)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have hk := (denom_start ht).inv_tendsto_nhdsGT_zero
  have h₁ : Tendsto (arg t a b) (𝓝[>] 0) atBot := by
    unfold arg
    simpa only [div_eq_mul_inv,Pi.inv_apply] using
      (h a).neg_mul_atTop (neg_neg_of_pos (mul_pos ha ht)) hk
  have h₂ : Tendsto (arg t (-a) b) (𝓝[>] 0) atTop := by
    unfold arg
    simpa only [div_eq_mul_inv,Pi.inv_apply] using
      (h (-a)).pos_mul_atTop (by rw [neg_mul,neg_neg]; positivity) hk
  have he := (((cdf_bot ht).comp h₁).const_mul (first t (a+b))).sub
    (((cdf_top ht).comp h₂).const_mul (first t (-a+b)))
  simpa only [mul_zero,mul_one,term,Function.comp_def] using he

theorem end_limit (ht : 0 < t) (hb : 0 < b) (a : ℝ) :
    Tendsto (term t a b) (𝓝[<] t) (𝓝 (first t (a+b))) := by
  have h : Tendsto (fun s => b*s-a*(t-s)) (𝓝[<] t) (𝓝 (b*t)) := by
    simpa using (show Continuous (fun s => b*s-a*(t-s)) by fun_prop).continuousWithinAt
      (x := t) (s := Iio t) |>.tendsto
  have h₁ : Tendsto (arg t a b) (𝓝[<] t) atTop := by
    unfold arg
    simpa only [div_eq_mul_inv,Pi.inv_apply] using
      h.pos_mul_atTop (mul_pos hb ht) (denom_end ht).inv_tendsto_nhdsGT_zero
  unfold term
  simpa only [mul_one,Function.comp_def] using
    ((cdf_top ht).comp h₁).const_mul (first t (a+b))

def majorant (t a : ℝ) := a * (√(2*π))⁻¹ * (4/a^2)^2 * √t

theorem first_bound (hs : 0 < s) (hst : s ≤ t) (ha : 0 < a) :
    first s a ≤ majorant t a := by
  have h : exp (-a^2/(2*s)) ≤ (4*s/a^2)^2 := by
    let u := a^2/(4*s)
    have he : exp (-u) ≤ 4*s/a^2 := by
      rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
      have h' : u ≤ exp u := by linarith [add_one_le_exp u]
      have h'' := (div_le_iff₀ (by positivity : 0 < 4*s)).mp h'
      linarith
    rw [show -a^2/(2*s) = -u + -u by unfold u; ring,exp_add,← pow_two]
    exact pow_le_pow_left₀ (exp_pos _).le he 2
  unfold first phi majorant
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (√(2*π)*√s)⁻¹))
    (by positivity : 0 ≤ a/s)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hst)
    (by positivity : 0 ≤ a*(√(2*π))⁻¹*(4/a^2)^2))
  apply le_of_eq
  field_simp
  rw [sq_sqrt hs.le]

theorem integral_exists (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s => first s a*first (t-s) b) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
  refine Integrable.mono' (integrable_const (majorant t a*majorant t b)) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold first phi
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  rw [Real.norm_of_nonneg (by unfold first phi; positivity)]
  exact mul_le_mul (first_bound hp hs.2.le ha) (first_bound hq (by linarith) hb)
    (by unfold first phi; positivity) (by unfold majorant; positivity)

/-- Convolution of the two Brownian first-passage densities, with both
endpoint singularities handled by an explicit primitive. -/
theorem convolution (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    (∫ s in (0:ℝ)..t, first s a * first (t-s) b) = first t (a+b) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun _ hs => primitive hs a b) (integral_exists ht ha hb) (start_limit ht ha b)
    ((end_limit ht hb a).sub (end_limit ht hb (-a)))]
  ring

theorem barrier_convolution (ht : 0 < t) {m : ℝ} (ha : m < a) (hb : m < b) :
    HasDerivAt (fun u => killed t (a-u) (b-u))
      (-2 * ∫ s in (0:ℝ)..t, first s (a-m)*first (t-s) (b-m)) m := by
  rw [convolution ht (sub_pos.mpr ha) (sub_pos.mpr hb),show a-m+(b-m) = a+b-2*m by ring]
  exact barrier_deriv ..

end OracleCount.Penalised.Extreme.Fast.ScanPassage
