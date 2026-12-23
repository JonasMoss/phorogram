module

public import LineCount.Bridge
public import LineUpper.Order
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # The normal, the Cauchy and the exponential density

The normal densities (any mean, any positive variance) and the Cauchy density are in H¹(ℝ) with
monotone tails and a finite moment of positive order. The exponential density λe^{-λx} has the same
properties on [0,∞), and its value at 0 is positive.

The corollaries give the number and the contents of the bins and the n^{1/3} threshold. For the
exponential density the limits are numbers: ∫(f|f'|)^{1/3} = 3/2 and ∫(f|f'|)^{2/3} = 3λ/4. The
first does not depend on λ, since the count does not depend on the scale. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open HalfRisk
open LineThreshold (Likely MonoTails)

/-! ### The normal densities -/

section normal
variable (μ : ℝ) {v : ℝ≥0}

theorem normal_eq (v : ℝ≥0) (x : ℝ) : gaussianPDFReal μ v x =
    (√(2*Real.pi*v))⁻¹*Real.exp (-(1/(2*v))*(x-μ)^2) := by
  rw [gaussianPDFReal]; congr 2; ring

/-- Moments of e^{-b(x-μ)²}. -/
theorem normal_int {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable fun x : ℝ => (x-μ)^k*Real.exp (-b*(x-μ)^2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := k)
    (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  simp only [Real.rpow_natCast] at h
  exact h.comp_sub_right μ

theorem normal_deriv (x : ℝ) : deriv (gaussianPDFReal μ v) x =
    -(1/v)*((x-μ)*gaussianPDFReal μ v x) := by
  have h1 : HasDerivAt (fun x : ℝ => -(1/(2*v))*(x-μ)^2) (-(1/v)*(x-μ)) x := by
    refine ((((hasDerivAt_id x).sub_const μ).pow 2).const_mul (-(1/(2*v)):ℝ)).congr_deriv ?_
    push_cast; simp only [id]; ring
  rw [funext (normal_eq μ v), (h1.exp.const_mul _).deriv]; ring

theorem normal_h1 (hv : v ≠ 0) : LineH1 (gaussianPDFReal μ v) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hb : (0:ℝ) < 1/v := by positivity
  have hsq (x : ℝ) : gaussianPDFReal μ v x ^ 2 =
      ((√(2*Real.pi*v))⁻¹)^2*Real.exp (-(1/v)*(x-μ)^2) := by
    rw [normal_eq, mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  refine lineH1_of_contDiff ⟨gaussianPDFReal_nonneg μ v, integrable_gaussianPDFReal μ v,
    integral_gaussianPDFReal_eq_one μ hv, ?_⟩ ?_ ?_
  · simp only [hsq]
    simpa using (normal_int μ hb 0).const_mul (((√(2*Real.pi*v))⁻¹)^2)
  · rw [funext (normal_eq μ v)]; fun_prop
  · refine ((normal_int μ hb 2).const_mul ((1/v)^2*((√(2*Real.pi*v))⁻¹)^2)).congr
      (ae_of_all _ fun x => ?_)
    simp only [normal_deriv]
    rw [mul_pow, mul_pow, hsq]; ring

theorem normal_tame (hv : v ≠ 0) : Tame (gaussianPDFReal μ v) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have hb : (0:ℝ) < 1/(2*v) := by positivity
  have hmono {x y : ℝ} (h : (x-μ)^2 ≤ (y-μ)^2) :
      gaussianPDFReal μ v y ≤ gaussianPDFReal μ v x := by
    rw [normal_eq, normal_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith
  refine ⟨⟨μ, fun x hx y _ hxy => hmono ?_⟩, ⟨μ, fun x _ y hy hxy => hmono ?_⟩, 2, two_pos, ?_⟩
  · have := mem_Ici.mp hx; nlinarith
  · have := mem_Iic.mp hy; nlinarith
  · have h1 (k : ℕ) : Integrable fun x => (x-μ)^k*gaussianPDFReal μ v x :=
      ((normal_int μ hb k).const_mul (√(2*Real.pi*v))⁻¹).congr (ae_of_all _ fun x => by
        simp only [normal_eq]; ring)
    refine (((h1 2).add ((h1 1).const_mul (2*μ))).add ((h1 0).const_mul (μ^2))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]; push_cast; ring

/-- **The count and the contents for normal samples.** -/
theorem normal_count_law (hv : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    LWHP (gaussianPDFReal μ v) fun _ X => ∃ τ : ℝ, 0 < τ ∧
      ∀ B, LineNear (gaussianPDFReal μ v) X τ B → CountLaw (gaussianPDFReal μ v) ε X B :=
  (line_count_law (normal_h1 μ hv) (normal_tame μ hv)).2.2 ε hε

/-- **The threshold for normal samples.** -/
theorem normal_threshold (hv : v ≠ 0) (K : ℕ → ℕ) :
    (∀ δ : ℝ, 0 < δ → Likely (tailLaw (gaussianPDFReal μ v)) fun n X => ∃ B : Bins,
      LineFit X B ∧ B.card ≤ K n ∧ lineLoss (gaussianPDFReal μ v) X B ≤
        (1 + δ) * lineOracle (gaussianPDFReal μ v) X) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  LineThreshold.line_threshold_iff (normal_h1 μ hv) (normal_tame μ hv).monoTails K

end normal

/-! ### The Cauchy density -/

/-- The Cauchy density. -/
def cauchyDensity (x : ℝ) : ℝ := (1+x^2)⁻¹/Real.pi

theorem cauchy_le (x : ℝ) : cauchyDensity x ≤ (1+x^2)⁻¹ :=
  div_le_self (by positivity) (by linarith [Real.two_le_pi])

theorem cauchy_pos (x : ℝ) : 0 < cauchyDensity x := by
  have := Real.pi_pos
  unfold cauchyDensity; positivity

theorem cauchy_smooth : ContDiff ℝ 1 cauchyDensity :=
  ((contDiff_const.add (contDiff_id.pow 2)).inv
    fun x : ℝ => (by positivity : 1+x^2 ≠ 0)).div_const _

theorem cauchy_deriv (x : ℝ) : |deriv cauchyDensity x| ≤ cauchyDensity x := by
  have h1 : 0 < 1+x^2 := by positivity
  have h2 : HasDerivAt (fun x : ℝ => 1+x^2) (2*x) x :=
    ((hasDerivAt_pow 2 x).const_add (1:ℝ)).congr_deriv (by push_cast; ring)
  have h3 : deriv cauchyDensity x = _ := ((h2.inv h1.ne').div_const Real.pi).deriv
  have h4 : deriv cauchyDensity x = -(2*x/(1+x^2))*cauchyDensity x := by
    rw [h3, cauchyDensity]; field_simp
  rw [h4, abs_mul, abs_neg, abs_of_pos (cauchy_pos x)]
  refine mul_le_of_le_one_left (cauchy_pos x).le ?_
  rw [abs_div, abs_of_pos h1, div_le_one h1, abs_mul, abs_two]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

theorem cauchy_h1 : LineH1 cauchyDensity := by
  have hi : Integrable cauchyDensity := integrable_inv_one_add_sq.div_const _
  have hle (x : ℝ) : cauchyDensity x ≤ 1 :=
    (cauchy_le x).trans (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x]))
  have hsq : Integrable fun x => cauchyDensity x ^ 2 := by
    refine hi.mono' (cauchy_smooth.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [cauchy_pos x, hle x]
  refine lineH1_of_contDiff ⟨fun x => (cauchy_pos x).le, hi, ?_, hsq⟩ cauchy_smooth ?_
  · simp only [cauchyDensity]
    rw [integral_div, integral_univ_inv_one_add_sq, div_self Real.pi_pos.ne']
  · refine hsq.mono' ((cauchy_smooth.continuous_deriv le_rfl).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (cauchy_deriv x) 2

theorem cauchy_tame : Tame cauchyDensity := by
  have hmono {x y : ℝ} (h : x^2 ≤ y^2) : cauchyDensity y ≤ cauchyDensity x := by
    have := Real.pi_pos
    unfold cauchyDensity; gcongr
  refine ⟨⟨0, fun x hx y _ hxy => hmono ?_⟩, ⟨0, fun x _ y hy hxy => hmono ?_⟩,
    1/2, by norm_num, ?_⟩
  · have := mem_Ici.mp hx; nlinarith
  · have := mem_Iic.mp hy; nlinarith
  · have h2 : Integrable fun x : ℝ => (1+‖x‖^2)^(-(3/2:ℝ)/2) :=
      integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
    refine h2.mono' ((continuous_abs.rpow_const fun _ => .inr (by norm_num)).mul
      cauchy_smooth.continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h1 : 0 < 1+x^2 := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (cauchy_pos x).le), Real.norm_eq_abs,
      sq_abs]
    have h3 : |x|^(1/2:ℝ) ≤ (1+x^2)^(1/4:ℝ) := by
      calc |x|^(1/2:ℝ) = (|x|^2)^(1/4:ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by rw [sq_abs]; linarith) (by norm_num)
    have h4 : cauchyDensity x ≤ (1+x^2)^(-1:ℝ) := by rw [Real.rpow_neg_one]; exact cauchy_le x
    calc _ ≤ (1+x^2)^(1/4:ℝ)*(1+x^2)^(-1:ℝ) := mul_le_mul h3 h4 (cauchy_pos x).le (by positivity)
      _ = _ := by rw [← Real.rpow_add h1]; norm_num

/-- **The count and the contents for Cauchy samples.** -/
theorem cauchy_count_law {ε : ℝ} (hε : 0 < ε) : LWHP cauchyDensity fun _ X => ∃ τ : ℝ, 0 < τ ∧
    ∀ B, LineNear cauchyDensity X τ B → CountLaw cauchyDensity ε X B :=
  (line_count_law cauchy_h1 cauchy_tame).2.2 ε hε

/-- **The threshold for Cauchy samples.** -/
theorem cauchy_threshold (K : ℕ → ℕ) :
    (∀ δ : ℝ, 0 < δ → Likely (tailLaw cauchyDensity) fun n X => ∃ B : Bins, LineFit X B ∧
      B.card ≤ K n ∧ lineLoss cauchyDensity X B ≤ (1+δ) * lineOracle cauchyDensity X) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  LineThreshold.line_threshold_iff cauchy_h1 cauchy_tame.monoTails K

/-! ### The exponential density -/

section exponential
variable {l : ℝ}

/-- The exponential density with rate l. Its values at negative arguments play no role. -/
def expDensity (l x : ℝ) : ℝ := l*Real.exp (-l*x)

theorem exp_deriv (l x : ℝ) : deriv (expDensity l) x = -l*expDensity l x := by
  have h1 : HasDerivAt (fun x : ℝ => -l*x) (-l) x := by
    simpa using (hasDerivAt_id x).const_mul (-l)
  have h2 : deriv (expDensity l) x = _ := (h1.exp.const_mul l).deriv
  rw [h2, expDensity]; ring

theorem exp_int {a : ℝ} (ha : 0 < a) : IntegrableOn (fun x => Real.exp (-a*x)) (Ici 0) ∧
    ∫ x in Ici 0, Real.exp (-a*x) = 1/a := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi, integral_Ici_eq_integral_Ioi]
  refine ⟨integrableOn_exp_mul_Ioi (by linarith) 0, ?_⟩
  rw [integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, neg_div_neg_eq]

theorem exp_h1 (hl : 0 < l) : HalfH1 (expDensity l) := by
  have hsq (x : ℝ) : expDensity l x ^ 2 = l^2*Real.exp (-(2*l)*x) := by
    rw [expDensity, mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
  have h1 := (exp_int (show 0 < 2*l by positivity)).1
  refine ⟨fun x _ => by unfold expDensity; positivity, fun b _ => ?_, ?_, ?_, ?_⟩
  · have : ContDiff ℝ 1 (expDensity l) := by unfold expDensity; fun_prop
    exact this.contDiffOn.absolutelyContinuousOnInterval
  · simp only [expDensity]
    rw [integral_const_mul, (exp_int hl).2]; field_simp
  · simp only [hsq]; exact h1.const_mul _
  · simp only [exp_deriv, mul_pow, hsq]; exact (h1.const_mul _).const_mul _

theorem exp_tame (hl : 0 < l) : HalfTame (expDensity l) := by
  refine ⟨⟨0, fun x _ y _ hxy => ?_⟩, 1, one_pos, ?_⟩
  · unfold expDensity
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hl.le
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num) one_pos
      hl).const_mul l).congr (ae_of_all _ fun x => ?_)
    simp only [Real.rpow_one, expDensity]; ring

/-- The powers of f|f'| on the half-line. -/
theorem exp_power (hl : 0 < l) {p : ℝ} (hp : 0 < p) :
    ∫ x in Ici 0, (expDensity l x*|deriv (expDensity l) x|)^p = l^(3*p-1)/(2*p) := by
  have h1 (x : ℝ) : (expDensity l x*|deriv (expDensity l) x|)^p =
      l^(3*p)*Real.exp (-(2*l*p)*x) := by
    have h2 : 0 < expDensity l x := by unfold expDensity; positivity
    rw [exp_deriv, abs_mul, abs_neg, abs_of_pos hl, abs_of_pos h2,
      show expDensity l x*(l*expDensity l x) = l^(3:ℝ)*Real.exp (-(2*l)*x) by
        rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, expDensity,
          show -(2*l)*x = -l*x + -l*x by ring, Real.exp_add]; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hl.le, ← Real.exp_mul]
    congr 2; ring
  simp only [h1]
  rw [integral_const_mul, (exp_int (show 0 < 2*l*p by positivity)).2, Real.rpow_sub hl,
    Real.rpow_one]
  field_simp

/-- **∫(f|f'|)^{1/3} = 3/2** for every rate. -/
theorem exp_rate (hl : 0 < l) : ∫ x in Ici 0, rate (expDensity l) x = 3/2 := by
  have h := exp_power hl (show (0:ℝ) < 1/3 by norm_num)
  rw [show (3:ℝ)*(1/3)-1 = 0 by norm_num, Real.rpow_zero] at h
  exact h.trans (by norm_num)

/-- **The limit of the scaled risk is C·3λ/4**, with C the constant `sharpC`. -/
theorem exp_limit (hl : 0 < l) : halfLimit (expDensity l) = SharpRisk.sharpC*(3*l/4) := by
  have h := exp_power hl (show (0:ℝ) < 2/3 by norm_num)
  rw [show (3:ℝ)*(2/3)-1 = 1 by norm_num, Real.rpow_one] at h
  rw [halfLimit, h]; ring

/-- **The count and the contents for exponential samples**: about (3/2) `countC` n^{2/3} bins. -/
theorem exp_count_law (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) :
    Likely (halfLaw (expDensity l)) fun _ X => ∃ τ : ℝ, 0 < τ ∧
      ∀ B, HalfNear (expDensity l) X τ B → LawAt (SharpCount.countC*(3/2)) ε X B := by
  have h := (half_law (exp_h1 hl) (exp_tame hl)).2.2 ε hε
  rwa [exp_rate hl] at h

/-- **The oracle risk for exponential samples.** -/
theorem exp_risk (hl : 0 < l) : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, halfOracle (expDensity l) X ∂sampleLaw n (halfLaw (expDensity l))) atTop
    (𝓝 (SharpRisk.sharpC*(3*l/4))) :=
  exp_limit hl ▸ (half_sharp_risk (exp_h1 hl)).2.2.2

/-- **The threshold for exponential samples.** -/
theorem exp_threshold (hl : 0 < l) (K : ℕ → ℕ) :
    (∀ δ : ℝ, 0 < δ → Likely (halfLaw (expDensity l)) fun n X => ∃ B : Bins, HalfFit X B ∧
      B.card ≤ K n ∧ halfLoss (expDensity l) X B ≤ (1+δ) * halfOracle (expDensity l) X) ↔
    Tendsto (fun n : ℕ => (K n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop :=
  LineThreshold.half_threshold_iff (exp_h1 hl) (exp_tame hl).monoTails K

end exponential

end OracleCount.LineCount
