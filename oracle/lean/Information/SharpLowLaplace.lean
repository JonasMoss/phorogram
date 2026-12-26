module

public import Information.SharpLowPoisson
public import Information.Laplace
import Mathlib.Tactic

@[expose] public section

/-! # The exponential moment of the noise of a block, to second order

`nz` is the scaled noise of one bin. `laplace_center` is the second-order expansion of a log
moment generating function, with a cubic remainder. It only uses an exponential bound on the lower
side. `block_laplace` applies it to the noise of some bins minus an average of capped noises over
shifted grids. Short bins are split off with Hölder's inequality at a cost of higher order. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.Information
open OracleCount.CLT

section General
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem exp_cubic {y : ℝ} (hy : 0 ≤ y) : exp y ≤ 1 + y + y^2/2 + y^3*exp y := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (y:ℂ) 3
  have e : Complex.exp y - ∑ m ∈ Finset.range 3, (y:ℂ)^m/(m.factorial:ℂ) =
      ((exp y - (1 + y + y^2/2) : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hy] at h
  linarith [(abs_le.mp h).2]

theorem laplace_center {H : Ω → ℝ} {h v s C θ : ℝ} (hH : Integrable H P)
    (hH2 : Integrable (fun x => (H x - h)^2) P) (he : ∫ x, H x ∂P = h)
    (hv : ∫ x, (H x - h)^2 ∂P ≤ v) (hs : 0 < s)
    (hi : Integrable (fun x => exp (-(s*(H x - h)))) P)
    (hC : ∫ x, exp (-(s*(H x - h))) ∂P ≤ C) (hθ : 0 ≤ θ) (hθs : θ ≤ s/2) :
    ∫ x, exp (-(θ*H x)) ∂P ≤ exp (-(θ*h) + θ^2/2*v + 48*(θ/s)^3*C) := by
  have pt (x : Ω) : exp (-(θ*(H x - h))) ≤ 1 - θ*(H x - h) + θ^2/2*(H x - h)^2 +
      48*(θ/s)^3*exp (-(s*(H x - h))) := by
    rcases le_total 0 (H x - h) with hx | hx
    · have h1 := exp_neg_quad (mul_nonneg hθ hx)
      have h2 : 0 ≤ 48*(θ/s)^3*exp (-(s*(H x - h))) := by positivity
      linarith [show (θ*(H x - h))^2/2 = θ^2/2*(H x - h)^2 by ring]
    · obtain ⟨z,hz⟩ : ∃ z, z = -(H x - h) := ⟨_,rfl⟩
      have hz0 : 0 ≤ z := by linarith
      rw [show H x - h = -z by linarith]
      have h1 := exp_cubic (mul_nonneg hθ hz0)
      have h2 := Real.pow_div_factorial_le_exp (s*z/2) (by positivity) 3
      have h3 : exp (θ*z) ≤ exp (s*z/2) := exp_le_exp.mpr (by nlinarith)
      have h4 : (θ*z)^3 ≤ 48*(θ/s)^3*exp (s*z/2) := by
        have : (θ*z)^3 = 8*(θ/s)^3*(s*z/2)^3 := by field_simp; try ring
        rw [this]
        have h5 : (s*z/2)^3 ≤ 6*exp (s*z/2) := by
          have : ((Nat.factorial 3 : ℕ):ℝ) = 6 := by norm_num [Nat.factorial]
          rw [this, div_le_iff₀ (by norm_num)] at h2; linarith
        calc _ ≤ 8*(θ/s)^3*(6*exp (s*z/2)) := by gcongr
          _ = _ := by ring
      have h6 : (θ*z)^3*exp (θ*z) ≤ 48*(θ/s)^3*exp (s*z) := by
        calc _ ≤ 48*(θ/s)^3*exp (s*z/2)*exp (s*z/2) := by gcongr
          _ = 48*(θ/s)^3*exp (s*z) := by rw [mul_assoc, ← exp_add]; ring_nf
      have e1 : -(θ * -z) = θ*z := by ring
      have e2 : -(s * -z) = s*z := by ring
      rw [e1, e2]
      linarith [show (θ*z)^2/2 = θ^2/2*(-z)^2 by ring]
  have i1 : Integrable (fun x => θ*(H x - h)) P := (hH.sub (integrable_const h)).const_mul θ
  have i2 : Integrable (fun x => 1 - θ*(H x - h)) P := (integrable_const 1).sub i1
  have i3 : Integrable (fun x => 1 - θ*(H x - h) + θ^2/2*(H x - h)^2) P := i2.add (hH2.const_mul _)
  have i4 := i3.add (hi.const_mul (48*(θ/s)^3))
  have h1 : ∫ x, exp (-(θ*(H x - h))) ∂P ≤ 1 + θ^2/2*v + 48*(θ/s)^3*C := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (exp_pos _).le) i4
      (ae_of_all _ pt)).trans ?_
    rw [integral_add' i3 (hi.const_mul _), integral_add i2 (hH2.const_mul _),
      integral_sub (integrable_const 1) i1, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_sub hH (integrable_const h), he]
    simp only [integral_const, probReal_univ, one_smul, sub_self, mul_zero, sub_zero]
    gcongr
  have e (x : Ω) : exp (-(θ*H x)) = exp (-(θ*h)) * exp (-(θ*(H x - h))) := by
    rw [← exp_add]; ring_nf
  simp only [e]
  rw [integral_const_mul, add_assoc, exp_add]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (exp_pos _).le
  linarith [add_one_le_exp (θ^2/2*v + 48*(θ/s)^3*C)]

theorem exp_int_of_bdd {X : Ω → ℝ} (hm : Measurable X) {b : ℝ} (hb : ∀ x, X x ≤ b) :
    Integrable (fun x => exp (X x)) P :=
  Integrable.of_mem_Icc 0 (exp b) (measurable_exp.comp hm).aemeasurable
    (ae_of_all _ fun x => ⟨(exp_pos _).le, exp_le_exp.mpr (hb x)⟩)

/-- Lower side of a nonnegative variable. -/
theorem laplace_lower {W : Ω → ℝ} (hW : Integrable W P) (hW2 : Integrable (fun x => W x^2) P)
    (h0 : ∀ x, 0 ≤ W x) {t c : ℝ} (ht : 0 ≤ t) (hc : ∫ x, W x^2 ∂P ≤ c) :
    ∫ x, exp (-(t*W x)) ∂P ≤ exp (-(t*∫ x, W x ∂P) + t^2/2*c) :=
  (laplace_quad hW hW2 h0 ht).trans (exp_le_exp.mpr (by gcongr))

/-- Upper side of a bounded variable. -/
theorem laplace_upper {W : Ω → ℝ} (hm : Measurable W) {M t c : ℝ} (h0 : ∀ x, 0 ≤ W x)
    (hM : ∀ x, W x ≤ M) (ht : 0 ≤ t) (htM : t*M ≤ 1) (hc : ∫ x, W x^2 ∂P ≤ c) :
    ∫ x, exp (t*W x) ∂P ≤ exp (t*(∫ x, W x ∂P) + t^2*c) := by
  have i1 : Integrable W P := Integrable.of_mem_Icc 0 M hm.aemeasurable
    (ae_of_all _ fun x => ⟨h0 x,hM x⟩)
  have i2 : Integrable (fun x => W x^2) P := Integrable.of_mem_Icc 0 (M^2)
    (hm.pow_const 2).aemeasurable (ae_of_all _ fun x =>
      ⟨sq_nonneg _,pow_le_pow_left₀ (h0 x) (hM x) 2⟩)
  have pt (x : Ω) : exp (t*W x) ≤ 1 + t*W x + t^2*W x^2 := by
    have h1 : |t*W x| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg ht (h0 x))]
      exact (mul_le_mul_of_nonneg_left (hM x) ht).trans htM
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)).2
    rw [← mul_pow]; linarith
  have i3 : Integrable (fun x => 1 + t*W x) P := (integrable_const 1).add (i1.const_mul t)
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => (exp_pos _).le)
    (i3.add (i2.const_mul _)) (ae_of_all _ pt)).trans ?_
  rw [integral_add' i3 (i2.const_mul _), integral_add (integrable_const 1) (i1.const_mul t),
    integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have : t^2*∫ x, W x^2 ∂P ≤ t^2*c := by gcongr
  linarith [add_one_le_exp (t*(∫ x, W x ∂P) + t^2*c)]

/-- The second factor may carry a much larger tilt. -/
theorem holder_split {H U : Ω → ℝ} (hH : Measurable H) (hU : Measurable U) {b u θ θ₁ E : ℝ}
    (hb : ∀ x, b ≤ H x) (hU0 : ∀ x, 0 ≤ U x) (hθ : 0 < θ) (hθ₁ : θ < θ₁)
    (h1 : ∫ x, exp (-(θ₁*U x)) ∂P ≤ exp (-(θ₁*u)))
    (h2 : ∫ x, exp (-(θ*(θ₁/(θ₁-θ))*H x)) ∂P ≤ exp E) :
    ∫ x, exp (-(θ*(U x + H x))) ∂P ≤ exp (-(θ*u) + (1-θ/θ₁)*E) := by
  have hθ₁0 : 0 < θ₁ := hθ.trans hθ₁
  have hd : 0 < θ₁-θ := sub_pos.mpr hθ₁
  have hpq : (θ₁/(θ₁-θ)).HolderConjugate (θ₁/θ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hd).mpr (by linarith), ?_⟩
    rw [inv_div, inv_div]; field_simp; ring
  have i1 : MemLp (fun x => exp (-(θ*H x))) (ENNReal.ofReal (θ₁/(θ₁-θ))) P := by
    refine MemLp.of_bound (by fun_prop) (exp (-(θ*b))) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hb x) hθ.le))
  have i2 : MemLp (fun x => exp (-(θ*U x))) (ENNReal.ofReal (θ₁/θ)) P := by
    refine MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le (hU0 x)))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun x => (exp_pos _).le)
    (ae_of_all _ fun x => (exp_pos _).le) i1 i2
  have e (x : Ω) : exp (-(θ*(U x + H x))) = exp (-(θ*H x)) * exp (-(θ*U x)) := by
    rw [← exp_add]; ring_nf
  have e1 (x : Ω) : exp (-(θ*H x))^(θ₁/(θ₁-θ)) = exp (-(θ*(θ₁/(θ₁-θ))*H x)) := by
    rw [← Real.exp_mul]; ring_nf
  have e2 (x : Ω) : exp (-(θ*U x))^(θ₁/θ) = exp (-(θ₁*U x)) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  simp only [e, e1, e2] at h ⊢
  have a1 : (∫ x, exp (-(θ*(θ₁/(θ₁-θ))*H x)) ∂P)^(1/(θ₁/(θ₁-θ))) ≤ exp ((1-θ/θ₁)*E) := by
    refine (Real.rpow_le_rpow (integral_nonneg fun x => (exp_pos _).le) h2 (by positivity)).trans_eq ?_
    rw [← Real.exp_mul]; congr 1; field_simp
  have a2 : (∫ x, exp (-(θ₁*U x)) ∂P)^(1/(θ₁/θ)) ≤ exp (-(θ*u)) := by
    refine (Real.rpow_le_rpow (integral_nonneg fun x => (exp_pos _).le) h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_mul]; congr 1; field_simp
  refine h.trans ?_
  rw [add_comm, exp_add]
  exact mul_le_mul a1 a2 (Real.rpow_nonneg (integral_nonneg fun x => (exp_pos _).le) _) (exp_pos _).le

end General

/-! ### The noise of one bin -/

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {F M : ℝ}

/-- The scaled squared error of the count of a bin. -/
def nz (μ : Measure ℝ) (n : ℕ) (e : ℝ × ℝ) (w : Batch) : ℝ :=
  cen μ n (Ico e.1 e.2) w^2/(n*(e.2-e.1))

/-- Mean density of a bin. -/
def dn (μ : Measure ℝ) (e : ℝ × ℝ) : ℝ := μ.real (Ico e.1 e.2)/(e.2-e.1)

omit [IsProbabilityMeasure μ] in
theorem nz_meas (e : ℝ × ℝ) : Measurable (nz μ n e) := ((cen_meas measurableSet_Ico).pow_const 2).div_const _

omit [IsProbabilityMeasure μ] in
theorem nz_field (e : ℝ × ℝ) {S : Set ℝ} (h : Ico e.1 e.2 ⊆ S) :
    Measurable[countField S] (nz μ n e) := by
  have h1 : Measurable[countField S] (cen μ n (Ico e.1 e.2)) :=
    (cen_field measurableSet_Ico).mono (countField_mono h) le_rfl
  let _ : MeasurableSpace Batch := countField S
  exact (h1.pow_const 2).div_const _

omit [IsProbabilityMeasure μ] in
theorem nz_nonneg {e : ℝ × ℝ} (h : e.1 < e.2) (w : Batch) : 0 ≤ nz μ n e w :=
  div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr h).le)

theorem nz_moments (hn : 0 < n) {e : ℝ × ℝ} (h : e.1 < e.2) :
    Integrable (nz μ n e) (poissonSample μ n) ∧ Integrable (fun w => nz μ n e w^2) (poissonSample μ n) ∧
    ∫ w, nz μ n e w ∂poissonSample μ n = dn μ e ∧
    (1/2 ≤ n*μ.real (Ico e.1 e.2) → ∫ w, nz μ n e w^2 ∂poissonSample μ n ≤ 5*dn μ e^2) := by
  have hh := sub_pos.mpr h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨i4,-,e2,e4⟩ := cen_moments (μ := μ) (n := n) (measurableSet_Ico (a := e.1) (b := e.2))
  have i2 : Integrable (fun w => cen μ n (Ico e.1 e.2) w^2) (poissonSample μ n) := by
    have : MemLp (cen μ n (Ico e.1 e.2)) 2 (poissonSample μ n) :=
      (cen_memLp measurableSet_Ico).mono_exponent (by norm_num)
    exact this.integrable_sq
  have q (w : Batch) : nz μ n e w^2 = cen μ n (Ico e.1 e.2) w^4/(n*(e.2-e.1))^2 := by
    unfold nz; rw [div_pow, ← pow_mul]
  simp only [q]
  refine ⟨i2.div_const _, i4.div_const _, ?_, fun hl => ?_⟩
  · unfold nz dn; rw [integral_div, e2]; field_simp
  · rw [integral_div, e4, div_le_iff₀ (by positivity)]
    unfold dn
    set p := μ.real (Ico e.1 e.2)
    have : 5*(p/(e.2-e.1))^2*(n*(e.2-e.1))^2 = 5*(n*p)^2 := by field_simp
    rw [this]; nlinarith

theorem nz_four (hn : 0 < n) {e : ℝ × ℝ} (h : e.1 < e.2) (hl : 1 ≤ n*μ.real (Ico e.1 e.2)) :
    Integrable (fun w => nz μ n e w^4) (poissonSample μ n) ∧
    ∫ w, nz μ n e w^4 ∂poissonSample μ n ≤ momC*dn μ e^4 := by
  have hh := sub_pos.mpr h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨i,b⟩ := cen_eight (μ := μ) (n := n) (measurableSet_Ico (a := e.1) (b := e.2)) hl
  have q (w : Batch) : nz μ n e w^4 = cen μ n (Ico e.1 e.2) w^8/(n*(e.2-e.1))^4 := by
    unfold nz; rw [div_pow, ← pow_mul]
  simp only [q]
  refine ⟨i.div_const _, ?_⟩
  rw [integral_div, div_le_iff₀ (by positivity)]
  refine b.trans_eq ?_
  unfold dn; field_simp

theorem nz_cov (hn : 0 < n) {e g : ℝ × ℝ} (h : e.1 < e.2) (h' : g.1 < g.2) :
    ∫ w, (nz μ n e w - dn μ e)*(nz μ n g w - dn μ g) ∂poissonSample μ n =
      (2*(n*μ.real (Ico e.1 e.2 ∩ Ico g.1 g.2))^2 + n*μ.real (Ico e.1 e.2 ∩ Ico g.1 g.2)) /
        (n^2*(e.2-e.1)*(g.2-g.1)) := by
  have hh := sub_pos.mpr h
  have hh' := sub_pos.mpr h'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨i1,j1,m1,-⟩ := nz_moments (μ := μ) hn h
  obtain ⟨i2,j2,m2,-⟩ := nz_moments (μ := μ) hn h'
  have L1 : MemLp (nz μ n e) 2 (poissonSample μ n) :=
    (memLp_two_iff_integrable_sq (nz_meas e).aestronglyMeasurable).mpr j1
  have L2 : MemLp (nz μ n g) 2 (poissonSample μ n) :=
    (memLp_two_iff_integrable_sq (nz_meas g).aestronglyMeasurable).mpr j2
  have ip : Integrable (fun w => nz μ n e w*nz μ n g w) (poissonSample μ n) := L1.integrable_mul L2
  have e0 (w : Batch) : (nz μ n e w - dn μ e)*(nz μ n g w - dn μ g) =
      nz μ n e w*nz μ n g w - dn μ g*nz μ n e w - dn μ e*nz μ n g w + dn μ e*dn μ g := by ring
  have a1 : Integrable (fun w => nz μ n e w*nz μ n g w - dn μ g*nz μ n e w) (poissonSample μ n) :=
    ip.sub (i1.const_mul _)
  have a2 : Integrable (fun w => nz μ n e w*nz μ n g w - dn μ g*nz μ n e w - dn μ e*nz μ n g w)
    (poissonSample μ n) := a1.sub (i2.const_mul _)
  simp only [e0]
  rw [integral_add a2 (integrable_const _), integral_sub a1 (i2.const_mul _),
    integral_sub ip (i1.const_mul _), integral_const_mul, integral_const_mul, m1, m2]
  have e1 (w : Batch) : nz μ n e w*nz μ n g w =
      cen μ n (Ico e.1 e.2) w^2*cen μ n (Ico g.1 g.2) w^2/(n*(e.2-e.1)*(n*(g.2-g.1))) := by
    unfold nz; field_simp
  simp only [e1]
  rw [integral_div, sq_cov measurableSet_Ico measurableSet_Ico]
  simp only [integral_const, probReal_univ, one_smul]
  unfold dn
  field_simp
  ring

/-- A short bin costs at least t, also at a large fixed tilt. -/
theorem short_laplace (hn : 0 < n) {e : ℝ × ℝ} (h : e.1 < e.2) {t θ₁ : ℝ} (hθ : 0 ≤ θ₁)
    (hF : 5*θ₁*dn μ e ≤ 1) (h1 : t ≤ dn μ e/2) (h2 : t ≤ n*(e.2-e.1)*dn μ e^2) :
    ∫ w, exp (-(θ₁*nz μ n e w)) ∂poissonSample μ n ≤ exp (-(θ₁*t)) := by
  have hh := sub_pos.mpr h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 0 ≤ dn μ e := div_nonneg measureReal_nonneg hh.le
  obtain ⟨i1,i2,m1,m2⟩ := nz_moments (μ := μ) hn h
  rcases le_total (1/2) (n*μ.real (Ico e.1 e.2)) with hl | hl
  · refine (laplace_lower i1 i2 (nz_nonneg h) hθ (m2 hl)).trans (exp_le_exp.mpr ?_)
    rw [m1]
    have : θ₁*dn μ e*(5*θ₁*dn μ e) ≤ θ₁*dn μ e*1 := by gcongr
    nlinarith
  · have pt (w : Batch) : t ≤ nz μ n e w := by
      refine h2.trans ?_
      have e1 : n*(e.2-e.1)*dn μ e^2 = (n*μ.real (Ico e.1 e.2))^2/(n*(e.2-e.1)) := by
        unfold dn; field_simp
      rw [e1]
      unfold nz
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      unfold cen
      have hl0 : 0 ≤ n*μ.real (Ico e.1 e.2) := by positivity
      rcases Nat.eq_zero_or_pos (countIn (Ico e.1 e.2) w) with h0 | h0
      · simp [h0]
      · have : (1:ℝ) ≤ countIn (Ico e.1 e.2) w := by exact_mod_cast h0
        nlinarith
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => (exp_pos _).le) (integrable_const _)
      (ae_of_all _ fun w => exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (pt w) hθ)))).trans_eq ?_
    simp

/-- Independence of functions of the noise of disjoint bins. -/
theorem nz_prod {ι : Type*} [Fintype ι] (e : ι → ℝ × ℝ)
    (hd : Pairwise fun i j => Disjoint (Ico (e i).1 (e i).2) (Ico (e j).1 (e j).2))
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, Measurable (φ i)) :
    ∫ w, ∏ i, φ i (nz μ n (e i) w) ∂poissonSample μ n =
      ∏ i, ∫ w, φ i (nz μ n (e i) w) ∂poissonSample μ n := by
  have ind : iIndepFun (fun i => nz μ n (e i)) (poissonSample μ n) :=
    (countIn_independent μ n (fun i => measurableSet_Ico) hd).comp
      (fun i (k:ℕ) => ((k:ℝ) - n*μ.real (Ico (e i).1 (e i).2))^2/(n*((e i).2-(e i).1)))
      (fun i => measurable_of_countable _)
  have h := (ind.comp φ hφ).integral_prod_eq_prod_integral
    fun i => ((hφ i).comp (nz_meas _)).aestronglyMeasurable
  simpa only [Finset.prod_apply, Function.comp_apply] using h

end OracleCount.Information
