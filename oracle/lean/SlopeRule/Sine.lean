module

public import SlopeRule.Main
public import FrequencyRule.Bias

/-! # Sine polynomials and the slope of the cosine series

`sin_parseval`: the sines are complete in L²[0,1]. `lowSlope_tendsto`: the slope of the cosine series
of f tends to f' in L² for every density in H¹[0,1]. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f u : ℝ → ℝ} {n m M : ℕ}

private theorem ii_neg {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1) :
    IntervalIntegrable (fun x => u (-x)) volume (-1) 0 := by
  simpa using ((IntervalIntegrable.iff_comp_neg).mp hu).symm

private theorem ii_ofReal {u : ℝ → ℝ} {a b : ℝ} (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun x => ((u x : ℝ) : ℂ)) volume a b := ⟨hu.1.ofReal, hu.2.ofReal⟩

/-- The odd extension. -/
def oddExt (u : ℝ → ℝ) (x : ℝ) : ℝ := if 0 < x then u x else -u (-x)

private theorem odd_right {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1) :
    IntervalIntegrable (oddExt u) volume 0 1 := by
  refine hu.congr fun x hx => ?_
  rw [uIoc_of_le zero_le_one] at hx
  simp [oddExt, hx.1]

private theorem odd_left {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1) :
    IntervalIntegrable (oddExt u) volume (-1) 0 := by
  have h1 : IntervalIntegrable (fun x => -u (-x)) volume (-1) 0 := (ii_neg hu).neg
  refine h1.congr fun x hx => ?_
  rw [uIoc_of_le (by norm_num)] at hx
  simp [oddExt, hx.2.not_gt]

private theorem odd_sq (u : ℝ → ℝ) (x : ℝ) : oddExt u x ^ 2 = if 0 < x then u x ^ 2 else u (-x) ^ 2 := by
  unfold oddExt; split_ifs <;> ring

private theorem odd_memLp (hu : MemLp u 2 unitVol) :
    MemLp (fun x => ((oddExt u x : ℝ) : ℂ)) 2 (volume.restrict (Ioc (-1:ℝ) 1)) := by
  have hi : IntervalIntegrable u volume 0 1 := by
    simpa using FrequencyRule.mul_int (memLp_const (1:ℝ)) hu
  have h2 := memLp_sq_int hu
  have e : Ioc (-1:ℝ) 1 = Ioc (-1) 0 ∪ Ioc 0 1 := (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have a1 : IntegrableOn (oddExt u) (Ioc (-1) 1) volume := by
    rw [e]; exact ((odd_left hi).1).union (odd_right hi).1
  have s2 : IntervalIntegrable (fun x => oddExt u x ^ 2) volume 0 1 := by
    refine h2.congr fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    simp [odd_sq, hx.1]
  have s1 : IntervalIntegrable (fun x => oddExt u x ^ 2) volume (-1) 0 := by
    have h1 : IntervalIntegrable (fun x => u (-x) ^ 2) volume (-1) 0 := ii_neg h2
    refine h1.congr fun x hx => ?_
    rw [uIoc_of_le (by norm_num)] at hx
    simp [odd_sq, hx.2.not_gt]
  have a2 : IntegrableOn (fun x => oddExt u x ^ 2) (Ioc (-1) 1) volume := by
    rw [e]; exact s1.1.union s2.1
  exact ((memLp_two_iff_integrable_sq a1.aestronglyMeasurable).mpr a2).ofReal

private theorem fourier_odd (hu : IntervalIntegrable u volume 0 1) (k : ℤ) :
    AddCircle.fourierCoeffOn (show (-1:ℝ) < 1 by norm_num) (fun x => ((oddExt u x : ℝ) : ℂ)) k =
      -Complex.I * ((∫ x in (0:ℝ)..1, u x * Real.sin (Real.pi * k * x) : ℝ) : ℂ) := by
  let c (x : ℝ) : ℂ := Complex.exp (-(Real.pi * k * x : ℝ) * Complex.I)
  have hc : Continuous c := by unfold c; fun_prop
  let F (x : ℝ) : ℂ := c x * ((oddExt u x : ℝ) : ℂ)
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have e : ∀ x : ℝ, (AddCircle.fourier (-k) (x : AddCircle ((1:ℝ) - -1))) •
      ((oddExt u x : ℝ) : ℂ) = F x := by
    intro x
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    simp only [F, c]
    congr 2
    push_cast; ring
  simp_rw [e]
  have i1 : IntervalIntegrable F volume (-1) 0 := (ii_ofReal (odd_left hu)).continuousOn_mul hc.continuousOn
  have i2 : IntervalIntegrable F volume 0 1 := (ii_ofReal (odd_right hu)).continuousOn_mul hc.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have h1 : ∫ x in (-1:ℝ)..0, F x = ∫ x in (0:ℝ)..1, -(c (-x) * ((u x : ℝ) : ℂ)) := by
    have k1 := intervalIntegral.integral_comp_neg (a := -1) (b := 0)
      fun x => -(c (-x) * ((u x : ℝ) : ℂ))
    simp only [neg_zero, neg_neg] at k1
    rw [← k1]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le (by norm_num)] at hx
    simp only [F, oddExt, hx.2.not_gt, ↓reduceIte]
    push_cast; ring
  have h2 : ∫ x in (0:ℝ)..1, F x = ∫ x in (0:ℝ)..1, c x * ((u x : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    simp only [F, oddExt, hx.1, ↓reduceIte]
  have j1 : IntervalIntegrable (fun x => -(c (-x) * ((u x : ℝ) : ℂ))) volume 0 1 :=
    ((ii_ofReal hu).continuousOn_mul (hc.comp continuous_neg).continuousOn).neg
  have j2 : IntervalIntegrable (fun x => c x * ((u x : ℝ) : ℂ)) volume 0 1 :=
    (ii_ofReal hu).continuousOn_mul hc.continuousOn
  rw [h1, h2, ← intervalIntegral.integral_add j1 j2, ← intervalIntegral.integral_ofReal]
  have h3 : ∫ x in (0:ℝ)..1, (-(c (-x) * ((u x : ℝ) : ℂ)) + c x * ((u x : ℝ) : ℂ)) =
      ∫ x in (0:ℝ)..1, (-2 * Complex.I) * ((u x * Real.sin (Real.pi * k * x) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [c]
    rw [← neg_mul, ← add_mul]
    push_cast
    rw [Complex.sin, show -((Real.pi:ℂ) * k * -(x:ℂ)) = Real.pi * k * x by ring]
    linear_combination ((u x : ℂ) * (Complex.exp (-(Real.pi * k * x) * Complex.I) -
      Complex.exp (Real.pi * k * x * Complex.I))) * Complex.I_sq
  rw [h3, intervalIntegral.integral_const_mul]
  norm_num
  rw [← mul_assoc]; congr 1; ring

/-- The squared sine coefficients sum to the squared norm. -/
theorem sin_parseval (hu : MemLp u 2 unitVol) :
    HasSum (fun k => (∫ x in (0:ℝ)..1, u x * sinB k x) ^ 2) (∫ x in (0:ℝ)..1, u x ^ 2) := by
  have hi : IntervalIntegrable u volume 0 1 := by
    simpa using FrequencyRule.mul_int (memLp_const (1:ℝ)) hu
  have h1 := AddCircle.hasSum_sq_fourierCoeffOn (show (-1:ℝ) < 1 by norm_num) (odd_memLp hu)
  simp_rw [fourier_odd hi, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at h1
  have h2 := memLp_sq_int hu
  have r1 : ∫ x in (0:ℝ)..1, oddExt u x ^ 2 = ∫ x in (0:ℝ)..1, u x ^ 2 := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    simp [odd_sq, hx.1]
  have r2 : ∫ x in (-1:ℝ)..0, oddExt u x ^ 2 = ∫ x in (0:ℝ)..1, u x ^ 2 := by
    have k1 := intervalIntegral.integral_comp_neg (a := -1) (b := 0) fun x => u x ^ 2
    simp only [neg_zero, neg_neg] at k1
    rw [← k1]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le (by norm_num)] at hx
    simp [odd_sq, hx.2.not_gt]
  have s2 : IntervalIntegrable (fun x => oddExt u x ^ 2) volume 0 1 := by
    refine h2.congr fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    simp [odd_sq, hx.1]
  have s1 : IntervalIntegrable (fun x => oddExt u x ^ 2) volume (-1) 0 := by
    have h1 : IntervalIntegrable (fun x => u (-x) ^ 2) volume (-1) 0 := ii_neg h2
    refine h1.congr fun x hx => ?_
    rw [uIoc_of_le (by norm_num)] at hx
    simp [odd_sq, hx.2.not_gt]
  have h3 : ((1:ℝ) - -1)⁻¹ • ∫ x in (-1:ℝ)..1, oddExt u x ^ 2 = ∫ x in (0:ℝ)..1, u x ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals s1 s2, r1, r2, smul_eq_mul]; ring
  rw [h3] at h1
  have h5 := h1.nat_add_neg
  convert h5 using 1
  · funext k
    have e1 : ∫ x in (0:ℝ)..1, u x * sinB k x =
        √2 * ∫ x in (0:ℝ)..1, u x * Real.sin (Real.pi * k * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by simp only [sinB]; ring
    have e2 : ∫ x in (0:ℝ)..1, u x * Real.sin (Real.pi * ((-(k:ℤ) : ℤ) : ℝ) * x) =
        -∫ x in (0:ℝ)..1, u x * Real.sin (Real.pi * k * x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      push_cast
      rw [show Real.pi * -(k:ℝ) * x = -(Real.pi * k * x) by ring, Real.sin_neg]; ring
    rw [e1, e2, mul_pow, Real.sq_sqrt zero_le_two]
    push_cast; ring
  · simp

/-! ### Sine polynomials -/

/-- Σ_{1 ≤ k ≤ M} b_k sinB k. -/
def sinePoly (M : ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 M, b k * sinB k x

theorem sinePoly_cont (M : ℕ) (b : ℕ → ℝ) : Continuous (sinePoly M b) := by
  unfold sinePoly; fun_prop

theorem sinePoly_memLp (M : ℕ) (b : ℕ → ℝ) : MemLp (sinePoly M b) 2 unitVol :=
  FrequencyRule.cont_memLp (sinePoly_cont M b)

theorem ortho_sq {e : ℕ → ℝ → ℝ} {s : Finset ℕ} (he : ∀ k ∈ s, Continuous (e k))
    (ho : ∀ j ∈ s, ∀ k ∈ s, ∫ x in (0:ℝ)..1, e j x * e k x = if j = k then 1 else 0) (a : ℕ → ℝ) :
    ∫ x in (0:ℝ)..1, (∑ k ∈ s, a k * e k x) ^ 2 = ∑ k ∈ s, a k ^ 2 := by
  have h := ortho_energy he ho (u := fun _ => 0) (FrequencyRule.cont_memLp continuous_const) a
  simpa only [sqDist, zero_sub, even_two.neg_pow, zero_mul, intervalIntegral.integral_zero,
    mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, zero_add] using h

theorem sin_ortho (M : ℕ) : ∀ j ∈ Finset.Icc 1 M, ∀ k ∈ Finset.Icc 1 M,
    ∫ x in (0:ℝ)..1, sinB j x * sinB k x = if j = k then 1 else 0 := fun _ hj _ hk =>
  sinB_ortho (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hk).1

/-- The squared distance of two sine polynomials. -/
theorem sinePoly_dist (hm : m ≤ M) (b c : ℕ → ℝ) :
    sqDist (sinePoly m b) (sinePoly M c) =
      ∑ k ∈ Finset.Icc 1 m, (b k - c k) ^ 2 + ∑ k ∈ Finset.Ioc m M, c k ^ 2 := by
  have hu : Finset.Icc 1 M = Finset.Icc 1 m ∪ Finset.Ioc m M := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hd : Disjoint (Finset.Icc 1 m) (Finset.Ioc m M) := Finset.disjoint_left.mpr fun k h1 h2 => by
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have e (x : ℝ) : sinePoly m b x - sinePoly M c x =
      ∑ k ∈ Finset.Icc 1 M, (if k ≤ m then b k - c k else -c k) * sinB k x := by
    rw [sinePoly, sinePoly, hu, Finset.sum_union hd, Finset.sum_union hd, ← sub_sub,
      ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left (Finset.mem_Icc.mp hk).2]; ring
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_right (Finset.mem_Ioc.mp hk).1.not_ge]; ring
  rw [sqDist]
  simp_rw [e]
  rw [ortho_sq (fun k _ => sinB_cont k) (sin_ortho M), hu, Finset.sum_union hd]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (Finset.mem_Icc.mp hk).2]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (Finset.mem_Ioc.mp hk).1.not_ge]; ring

/-- The slope of the partial sum of the cosine series. -/
def lowSlope (M : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := sinePoly M fun k => -(Real.pi * k) * coef f k

theorem lowPart_deriv (hf : MemLp f 2 unitVol) (M : ℕ) (x : ℝ) :
    HasDerivAt (lowPart M f) (lowSlope M f x) x := by
  have e : lowPart M f = fun x => ∑ k ∈ Finset.Icc 1 M, coef f k * cosB k x + coef f 0 := by
    rw [lowPart_eq hf]
    funext y
    rw [Finset.sum_range_succ', cosB_zero, mul_one]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => coef f k * cosB k y) 0 M 1]
    rfl
  rw [e]
  refine HasDerivAt.add_const _ ?_
  have := HasDerivAt.fun_sum (u := Finset.Icc 1 M) (A := fun k x => coef f k * cosB k x)
    (A' := fun k => coef f k * (-(Real.pi * k) * sinB k x)) (x := x)
    fun k hk => (cosB_deriv (Finset.mem_Icc.mp hk).1 x).const_mul _
  refine this.congr_deriv ?_
  exact Finset.sum_congr rfl fun k _ => by ring

theorem slope_coef (h : H1Density f) {k : ℕ} (hk : 0 < k) :
    ∫ x in (0:ℝ)..1, deriv f x * sinB k x = -(Real.pi * k) * coef f k := by
  have := coef_deriv h.ac hk; linarith

/-- The slope of the cosine series tends to f' in L². -/
theorem lowSlope_tendsto (h : H1Density f) :
    Tendsto (fun m => sqDist (lowSlope m f) (deriv f)) atTop (𝓝 0) := by
  have hd := deriv_memLp h
  have h1 := ((tendsto_add_atTop_iff_nat 1).mpr (sin_parseval hd).tendsto_sum_nat).const_sub
    (∫ x in (0:ℝ)..1, deriv f x ^ 2)
  rw [sub_self] at h1
  refine h1.congr fun m => ?_
  rw [sqDist_comm]
  have k1 := ortho_energy (fun k _ => sinB_cont k) (sin_ortho m) hd
    fun k => -(Real.pi * k) * coef f k
  have k2 : ∑ k ∈ Finset.Icc 1 m, -(Real.pi * k) * coef f k *
      (∫ x in (0:ℝ)..1, deriv f x * sinB k x) =
      ∑ k ∈ Finset.Icc 1 m, (-(Real.pi * k) * coef f k) ^ 2 :=
    Finset.sum_congr rfl fun k hk => by rw [slope_coef h (Finset.mem_Icc.mp hk).1]; ring
  rw [k2] at k1
  have k3 : ∑ k ∈ Finset.range (m+1), (∫ x in (0:ℝ)..1, deriv f x * sinB k x) ^ 2 =
      ∑ k ∈ Finset.Icc 1 m, (-(Real.pi * k) * coef f k) ^ 2 := by
    rw [Finset.sum_range_succ']
    have h0 : ∫ x in (0:ℝ)..1, deriv f x * sinB 0 x = 0 := by simp [sinB]
    rw [h0, zero_pow two_ne_zero, add_zero, Finset.range_eq_Ico, Finset.sum_Ico_add'
      (fun k => (∫ x in (0:ℝ)..1, deriv f x * sinB k x) ^ 2) 0 m 1]
    exact Finset.sum_congr rfl fun k hk => by rw [slope_coef h (Finset.mem_Icc.mp hk).1]
  rw [k3]
  change _ = sqDist (deriv f) (fun x => ∑ k ∈ Finset.Icc 1 m, -(Real.pi * k) * coef f k * sinB k x)
  rw [k1]; ring

/-- The squared norm of the frequencies in (m, M] of the slope. -/
def midTrue (m M : ℕ) (f : ℝ → ℝ) : ℝ := ∑ k ∈ Finset.Ioc m M, (Real.pi * k * coef f k) ^ 2

theorem midTrue_nonneg (m M : ℕ) (f : ℝ → ℝ) : 0 ≤ midTrue m M f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem midTrue_le (h : H1Density f) (m M : ℕ) : midTrue m M f ≤ sqDist (lowSlope m f) (deriv f) := by
  rcases le_total M m with hm | hm
  · rw [midTrue, Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; exact sqDist_nonneg _ _
  rw [sqDist_comm]
  have hd := deriv_memLp h
  have k1 := ortho_energy (fun k _ => sinB_cont k) (sin_ortho m) hd
    fun k => -(Real.pi * k) * coef f k
  have k2 : ∑ k ∈ Finset.Icc 1 m, -(Real.pi * k) * coef f k *
      (∫ x in (0:ℝ)..1, deriv f x * sinB k x) =
      ∑ k ∈ Finset.Icc 1 m, (-(Real.pi * k) * coef f k) ^ 2 :=
    Finset.sum_congr rfl fun k hk => by rw [slope_coef h (Finset.mem_Icc.mp hk).1]; ring
  rw [k2] at k1
  have k3 := sin_bessel hd M
  have hu : Finset.Icc 1 M = Finset.Icc 1 m ∪ Finset.Ioc m M := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdj : Disjoint (Finset.Icc 1 m) (Finset.Ioc m M) := Finset.disjoint_left.mpr fun k h1 h2 => by
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have k4 : ∑ k ∈ Finset.Icc 1 M, (∫ x in (0:ℝ)..1, deriv f x * sinB k x) ^ 2 =
      ∑ k ∈ Finset.Icc 1 m, (-(Real.pi * k) * coef f k) ^ 2 + midTrue m M f := by
    rw [hu, Finset.sum_union hdj, midTrue]
    congr 1
    · exact Finset.sum_congr rfl fun k hk => by rw [slope_coef h (Finset.mem_Icc.mp hk).1]
    · exact Finset.sum_congr rfl fun k hk => by
        rw [slope_coef h (by have := (Finset.mem_Ioc.mp hk).1; omega)]; ring
  change _ ≤ sqDist (deriv f) (fun x => ∑ k ∈ Finset.Icc 1 m, -(Real.pi * k) * coef f k * sinB k x)
  rw [k1]; linarith

end OracleCount.SlopeRule
