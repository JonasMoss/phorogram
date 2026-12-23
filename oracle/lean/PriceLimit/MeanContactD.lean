module

public import PriceLimit.MeanContactScale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! # Lemma D

The mean cost of the contacts with a constant level is `aN N p` times the mean local time, up to a
small factor. ψ = m_N - a h has integral 0, so its mean over a normal variable of variance i is at
most 21/i (`smooth_mean`). The sum over i < R grows like log R only. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

/-! ### A function with integral 0 -/

theorem gauss_exp_lip (x y : ℝ) :
    |Real.exp (-x^2/2) - Real.exp (-y^2/2)| ≤ Real.exp (-(1/2)) * |x-y| := by
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t^2/2)) (Real.exp (-t^2/2) * (-t)) t := by
    have h2 : HasDerivAt (fun t : ℝ => -t^2/2) (-t) t := by
      refine (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv ?_
      norm_num; ring
    exact h2.exp
  have h3 (t : ℝ) : ‖Real.exp (-t^2/2) * (-t)‖ ≤ Real.exp (-(1/2)) := by
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_neg]
    have h4 : |t| ≤ Real.exp ((t^2-1)/2) := by
      have := Real.add_one_le_exp ((t^2-1)/2)
      nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    calc _ ≤ Real.exp (-t^2/2) * Real.exp ((t^2-1)/2) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h5 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ)
    (fun t _ => (h1 t).hasDerivWithinAt) (fun t _ => h3 t) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h5

theorem abs_gauss_exp : Integrable (fun z : ℝ => |z| * Real.exp (-z^2/2)) ∧
    ∫ z : ℝ, |z| * Real.exp (-z^2/2) = 2 := by
  have h0 : 0 < √(2*Real.pi) := by positivity
  have h1 (z : ℝ) : |z| * Real.exp (-z^2/2) = √(2*Real.pi) * (gaussianPDFReal 0 1 z * |z|) := by
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    field_simp
  simp only [h1]
  refine ⟨(dens_integrable abs_integrable).const_mul _, ?_⟩
  rw [integral_const_mul, ← gauss_dens, abs_mean]
  field_simp

/-- The mean of a function with integral 0 over a normal variable of variance s². -/
theorem smooth_mean {ψ : ℝ → ℝ} (hψ : Integrable ψ) (h0 : ∫ x, ψ x = 0)
    (hb : ∀ x, |ψ x| ≤ 43*Real.exp (-x^2/2)) {s : ℝ} (hs : 0 < s) (y : ℝ) :
    |∫ t, ψ (y+s*t) ∂gaussianReal 0 1| ≤ 21/s^2 := by
  obtain ⟨c, hc⟩ : ∃ c, c = (√(2*Real.pi))⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have h1 : ∫ t, ψ (y+s*t) ∂gaussianReal 0 1 =
      s⁻¹ * ∫ x, c*Real.exp (-((x-y)/s)^2/2) * ψ x := by
    have h2 := Measure.integral_comp_mul_left
      (fun x => c*Real.exp (-(x/s)^2/2) * ψ (y+x)) s
    have h3 := integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun x => c*Real.exp (-((x-y)/s)^2/2) * ψ x) y
    simp only [add_sub_cancel_left] at h3
    rw [h3, abs_of_pos (inv_pos.2 hs), smul_eq_mul] at h2
    rw [gauss_dens, ← h2]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, ← hc]
    rw [mul_div_cancel_left₀ _ hs.ne']
  have h2 : Integrable fun x => c*Real.exp (-((x-y)/s)^2/2) * ψ x := by
    refine hψ.bdd_mul (c := c) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_pos hc0]
    refine mul_le_of_le_one_right hc0.le (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ ((x-y)/s)^2 := sq_nonneg _
    linarith
  have h3 : ∫ x, c*Real.exp (-((x-y)/s)^2/2) * ψ x =
      ∫ x, (c*Real.exp (-((x-y)/s)^2/2) * ψ x - c*Real.exp (-((0-y)/s)^2/2) * ψ x) := by
    rw [integral_sub h2 (hψ.const_mul _), integral_const_mul, h0, mul_zero, sub_zero]
  obtain ⟨i1, i2⟩ := abs_gauss_exp
  have h4 : |∫ x, c*Real.exp (-((x-y)/s)^2/2) * ψ x| ≤ c*Real.exp (-(1/2))/s*43*2 := by
    rw [h3, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i1.const_mul (c*Real.exp (-(1/2))/s*43))
      (ae_of_all _ fun x => ?_)).trans_eq (by rw [integral_const_mul, i2])
    have h5 := gauss_exp_lip ((x-y)/s) ((0-y)/s)
    have h6 : (x-y)/s - (0-y)/s = x/s := by ring
    rw [h6, abs_div, abs_of_pos hs] at h5
    rw [Real.norm_eq_abs, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos hc0]
    calc _ ≤ c*(Real.exp (-(1/2))*(|x|/s))*(43*Real.exp (-x^2/2)) := by gcongr; exact hb x
      _ = _ := by ring
  have h7 : c*Real.exp (-(1/2))*86 ≤ 21 := by
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    have e1 : c^2 = (2*Real.pi)⁻¹ := by
      rw [hc, inv_pow, Real.sq_sqrt (by positivity)]
    have e2 : Real.exp (-(1/2))^2 = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]; norm_num
    rw [mul_pow, mul_pow, e1, e2, ← mul_inv, inv_mul_le_iff₀ (by positivity)]
    have h8 := Real.pi_gt_d2
    have h9 := Real.exp_one_gt_d9
    have : (3.14:ℝ)*2.718 ≤ Real.pi*Real.exp 1 := by gcongr; linarith
    norm_num at this ⊢
    linarith
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hs)]
  calc _ ≤ s⁻¹*(c*Real.exp (-(1/2))/s*43*2) := by gcongr
    _ = c*Real.exp (-(1/2))*86/s^2 := by field_simp; ring
    _ ≤ _ := by gcongr

/-- The sum of the means for the variances 0, …, R-1. -/
theorem smooth_sum {ψ : ℝ → ℝ} (hψ : Integrable ψ) (h0 : ∫ x, ψ x = 0)
    (hb : ∀ x, |ψ x| ≤ 43*Real.exp (-x^2/2)) {R : ℕ} (hR : 0 < R) (y : ℝ) :
    |∑ i ∈ Finset.range R, ∫ t, ψ (y+√(i:ℝ)*t) ∂gaussianReal 0 1| ≤ 64*(1+Real.log R) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  have h1 (i : ℕ) : |∫ t, ψ (y+√((i+1:ℕ):ℝ)*t) ∂gaussianReal 0 1| ≤ 21*((i:ℝ)+1)⁻¹ := by
    refine (smooth_mean hψ h0 hb (Real.sqrt_pos.2 (by positivity)) y).trans (le_of_eq ?_)
    rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
  have h2 : |∫ t, ψ (y+√((0:ℕ):ℝ)*t) ∂gaussianReal 0 1| ≤ 43 := by
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, add_zero, integral_const, probReal_univ,
      one_smul]
    refine (hb y).trans (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.2 ?_))
    nlinarith [sq_nonneg y]
  have h3 : ∑ i ∈ Finset.range r, ((i:ℝ)+1)⁻¹ ≤ 1 + Real.log (r+1:ℕ) := by
    have h4 := harmonic_le_one_add_log (r+1)
    rw [harmonic, Rat.cast_sum] at h4
    push_cast at h4 ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ r)) fun i _ _ => by positivity) h4
  have h5 : 0 ≤ Real.log (r+1:ℕ) := Real.log_natCast_nonneg _
  rw [Finset.sum_range_succ']
  refine (abs_add_le _ _).trans ?_
  have h6 := (Finset.abs_sum_le_sum_abs (fun i : ℕ => ∫ t, ψ (y+√((i+1:ℕ):ℝ)*t) ∂gaussianReal 0 1)
    (Finset.range r)).trans (Finset.sum_le_sum fun i _ => h1 i)
  rw [← Finset.mul_sum] at h6
  change _ ≤ 64*(1+Real.log (r+1:ℕ))
  linarith

/-! ### The mean cost at a constant level -/

/-- The law of the height at the start of the i-th block. -/
theorem start_law {d : ℝ} {n : ℕ} (hd : 0 < d) (hn : 0 < n) {F : ℝ → ℝ} (hF : Measurable F)
    (i : ℕ) (z : ℝ) : ∫ g, F ((z + path d g (i*n))/√(n*d)) ∂gaussLaw =
      ∫ t, F (z/√(n*d) + √(i:ℝ)*t) ∂gaussianReal 0 1 := by
  have hw : 0 < √(n*d) := by positivity
  rw [path_integral hd.le (i*n) (F := fun x => F ((z+x)/√(n*d))) (hF.comp (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  congr 1
  push_cast
  rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg i)]
  field_simp

theorem comp_integrable {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ}
    (hb : ∀ x, |F x| ≤ C*Real.exp (-x^2/2)) (hC : 0 ≤ C) (y s : ℝ) :
    Integrable (fun t => F (y+s*t)) (gaussianReal 0 1) := by
  refine (integrable_const C).mono' (hF.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun t => (hb _).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 ?_)))
  nlinarith [sq_nonneg (y+s*t)]

/-- The upper bound for the sum of the means of m_N. -/
theorem mN_sum_le {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (R : ℕ) (y : ℝ) :
    ∑ i ∈ Finset.range R, ∫ t, mN N p (y+√(i:ℝ)*t) ∂gaussianReal 0 1 ≤
      24*√R*Real.exp (-(y^2/(2*R))) := by
  have h1 (i : ℕ) : ∫ t, mN N p (y+√(i:ℝ)*t) ∂gaussianReal 0 1 ≤
      12*((√((i:ℝ)+1))⁻¹ * Real.exp (-(y^2/(2*((i:ℝ)+1))))) := by
    have h2 := integral_mono_of_nonneg (μ := gaussianReal 0 1)
      (ae_of_all _ fun t => mN_nonneg hN hp (y+√(i:ℝ)*t))
      ((exp_sq_integrable (a := 1/2) (by norm_num) y (√(i:ℝ))).const_mul 12)
      (ae_of_all _ fun t => (mN_le hN hp _).trans_eq (by congr 2; ring))
    refine h2.trans (le_of_eq ?_)
    rw [integral_const_mul, exp_sq_integral (by norm_num), Real.sq_sqrt (Nat.cast_nonneg i)]
    have h3 : 1+2*(1/2)*(i:ℝ) = i+1 := by ring
    rw [h3]
    congr 4; field_simp
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range R) => h1 i
  rw [← Finset.mul_sum] at h4
  linarith [visit_sum (R := R) y]

/-- The mean of X^M as a sum over the blocks. -/
theorem XM_mean {N R p j n : ℕ} {σ d : ℝ} (hN : 0 < N) (hp : 0 < p) (hj : 0 < j) (hσ : 0 < σ)
    (hd : p*j*d = σ) (hn : n = N*p*j) (z : ℝ) :
    ∫ g, XM σ d R n j g z ∂gaussLaw = √(N*σ) * ∑ i ∈ Finset.range R,
      ∫ g, mN N p ((z + path d g (i*n))/√(N*σ)) ∂gaussLaw := by
  have hpj : (0:ℝ) < p*j := by positivity
  have hd0 : 0 < d := pos_of_mul_pos_right (hd ▸ hσ) hpj.le
  have hn0 : 0 < n := by rw [hn]; positivity
  have h1 : σ^3 = σ^(5/2:ℝ) * √σ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hσ, ← Real.rpow_natCast]; norm_num
  have h2 : 0 < σ^(5/2:ℝ) := by positivity
  unfold XM
  rw [integral_div, integral_finsetSum _ fun i _ =>
    blk_path_integrable hd0 (by positivity) z j (by gcongr; omega)]
  simp only [blk_mean hN hp hj hσ hd hn]
  rw [← Finset.mul_sum, ← Finset.mul_sum, h1, Real.sqrt_mul (Nat.cast_nonneg N)]
  field_simp

/-- Lemma D(c). -/
theorem XM_mean_near {N R p j : ℕ} {σ d : ℝ} (hN : 0 < N) (hR : 0 < R) (hp : 0 < p) (hj : 0 < j)
    (hσ : 0 < σ) (hd : p*j*d = σ) (z : ℝ) :
    |∫ g, XM σ d R (N*p*j) j g z ∂gaussLaw - aN N p * (√(R*N*σ) * hat (z/√(R*N*σ)))| ≤
      123*√((1 + Real.log R)/√R)*√(R*N*σ)*Real.exp (-(|z|/√(R*N*σ))) := by
  have hpj : (0:ℝ) < p*j := by positivity
  have hd0 : 0 < d := pos_of_mul_pos_right (hd ▸ hσ) hpj.le
  obtain ⟨n, hn⟩ : ∃ n, n = N*p*j := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  have hnd : (n:ℝ)*d = N*σ := by rw [hn, ← hd]; push_cast; ring
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  obtain ⟨ha0, ha⟩ := aN_bounds N p
  set a := aN N p with haN
  obtain ⟨w, hw⟩ : ∃ w, w = √(N*σ) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = √(R*N*σ) := ⟨_, rfl⟩
  have hWw : W = √R*w := by rw [hW, hw, mul_assoc, Real.sqrt_mul hR0.le]
  have hW0 : 0 < W := by rw [hWw]; positivity
  obtain ⟨y, hy⟩ : ∃ y, y = z/w := ⟨_, rfl⟩
  have hm := mN_measurable N p
  have hh : Measurable hat := hat_continuous.measurable
  have hbm (x) : |mN N p x| ≤ 12*Real.exp (-x^2/2) := by
    rw [abs_of_nonneg (mN_nonneg hN hp x)]; exact mN_le hN hp x
  have hbh (x) : |hat x| ≤ 1*Real.exp (-x^2/2) := by
    rw [abs_of_nonneg (hat_nonneg x), one_mul]; exact hat_le_sq x
  -- the two means as sums
  have e1 : ∫ g, XM σ d R n j g z ∂gaussLaw = w * ∑ i ∈ Finset.range R,
      ∫ t, mN N p (y+√(i:ℝ)*t) ∂gaussianReal 0 1 := by
    rw [XM_mean hN hp hj hσ hd hn, ← hw]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := start_law hd0 hn0 hm i z
    rwa [hnd, ← hw, ← hy] at this
  have e2 : W * hat (z/W) = w * ∑ i ∈ Finset.range R,
      ∫ t, hat (y+√(i:ℝ)*t) ∂gaussianReal 0 1 := by
    have h1 := hat_walk hd0 hn0 R z
    rw [mul_assoc (R:ℝ) n d, hnd, ← mul_assoc, ← hW, ← hw] at h1
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := start_law hd0 hn0 hh i z
    rw [hnd, ← hw, ← hy] at this
    rw [integral_const_mul, this]
  -- the difference has integral 0
  let ψ (x : ℝ) : ℝ := mN N p x - a*hat x
  have hψ : Integrable ψ := (mN_integrable hN hp).sub (hat_integrable.const_mul a)
  have hψ0 : ∫ x, ψ x = 0 := by
    simp only [ψ]
    rw [integral_sub (mN_integrable hN hp) (hat_integrable.const_mul a), integral_const_mul,
      hat_integral, mul_one, haN, aN, sub_self]
  have hψb (x) : |ψ x| ≤ 43*Real.exp (-x^2/2) := by
    have h1 : |a*hat x| ≤ 31*Real.exp (-x^2/2) := by
      rw [abs_mul, abs_of_nonneg ha0]
      have := hbh x
      rw [one_mul] at this
      exact mul_le_mul ha this (abs_nonneg _) (by norm_num)
    have := abs_sub (mN N p x) (a*hat x)
    simp only [ψ]
    linarith [hbm x]
  have e3 : ∫ g, XM σ d R n j g z ∂gaussLaw - a*(W*hat (z/W)) = w * ∑ i ∈ Finset.range R,
      ∫ t, ψ (y+√(i:ℝ)*t) ∂gaussianReal 0 1 := by
    rw [e1, e2, mul_left_comm, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ψ]
    rw [integral_sub (comp_integrable hm hbm (by norm_num) _ _)
      ((comp_integrable hh hbh (by norm_num) _ _).const_mul a), integral_const_mul]
  -- the first bound
  have b1 : |∫ g, XM σ d R n j g z ∂gaussLaw - a*(W*hat (z/W))| ≤ w*(64*(1+Real.log R)) := by
    rw [e3, abs_mul, abs_of_pos hw0]
    exact mul_le_mul_of_nonneg_left (smooth_sum hψ hψ0 hψb hR y) hw0.le
  -- the second bound
  have hx : y^2/(2*R) = (z/W)^2/2 := by
    rw [hy, hWw, div_pow, div_pow, mul_pow, Real.sq_sqrt hR0.le]; field_simp
  have b2 : |∫ g, XM σ d R n j g z ∂gaussLaw - a*(W*hat (z/W))| ≤
      31*W*Real.exp (-((z/W)^2/2)) := by
    have h1 : 0 ≤ ∫ g, XM σ d R n j g z ∂gaussLaw := by
      rw [e1]
      exact mul_nonneg hw0.le (Finset.sum_nonneg fun i _ => integral_nonneg fun t =>
        mN_nonneg hN hp _)
    have h2 : ∫ g, XM σ d R n j g z ∂gaussLaw ≤ 24*W*Real.exp (-((z/W)^2/2)) := by
      rw [e1, ← hx, hWw]
      calc _ ≤ w*(24*√R*Real.exp (-(y^2/(2*R)))) := by gcongr; exact mN_sum_le hN hp R y
        _ = _ := by ring
    have h3 : 0 ≤ a*(W*hat (z/W)) := mul_nonneg ha0 (mul_nonneg hW0.le (hat_nonneg _))
    have h4 : a*(W*hat (z/W)) ≤ 31*(W*Real.exp (-((z/W)^2/2))) := by
      have := hat_le_sq (z/W)
      rw [neg_div] at this
      exact mul_le_mul ha (mul_le_mul_of_nonneg_left this hW0.le)
        (mul_nonneg hW0.le (hat_nonneg _)) (by norm_num)
    have h5 : 0 ≤ W*Real.exp (-((z/W)^2/2)) := by positivity
    rw [abs_le]
    constructor <;> linarith
  -- the geometric mean
  rw [← hn, ← hW]
  set E := |∫ g, XM σ d R n j g z ∂gaussLaw - a*(W*hat (z/W))|
  have hL : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  have hq := exp_quarter (z/W)
  rw [abs_div, abs_of_pos hW0] at hq
  set v := Real.exp (-(|z|/W))
  have hv : Real.exp (-((z/W)^2/2)) ≤ (Real.exp 1*v)^2 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.exp_nonneg _) hq 2)
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h9 := Real.exp_one_lt_d9
  have he2 : Real.exp 1^2 ≤ 7.39 := by
    refine (pow_le_pow_left₀ (Real.exp_nonneg 1) h9.le 2).trans (by norm_num)
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsR : 0 < √(R:ℝ) := by positivity
  calc E^2 = E*E := sq E
    _ ≤ (w*(64*(1+Real.log R)))*(31*W*Real.exp (-((z/W)^2/2))) :=
        mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
    _ ≤ (w*(64*(1+Real.log R)))*(31*W*(Real.exp 1*v)^2) := by gcongr
    _ = 1984*Real.exp 1^2*((1+Real.log R)/√R)*W^2*v^2 := by rw [hWw]; field_simp; ring
    _ ≤ 123^2*((1+Real.log R)/√R)*W^2*v^2 := by gcongr; linarith
    _ = _ := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]

/-- **Lemma D.** -/
theorem lemD : LemD :=
  ⟨aN_bounds, fun _ _ _ _ _ _ z hN hR hp hj hσ hd => XM_mean_near hN hR hp hj hσ hd z⟩

end OracleCount.PriceLimit
