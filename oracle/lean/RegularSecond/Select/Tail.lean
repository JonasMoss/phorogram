module

public import RegularSecond.Select.Risk

/-! # A tail bound for sums of bounded functions of the sample -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {m n j l : ℕ}

/-- One observation: $\mathbb Ee^{\theta(g-\mathbb Eg)}\le e^{\theta^2\mathbb Eg^2}$ if $2\theta|g|\le1$. -/
theorem exp_moment_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ → ℝ} (hg : Measurable g)
    {b θ : ℝ} (hb : ∀ x, |g x| ≤ b) (hθ : 2 * |θ| * b ≤ 1) :
    ∫ x, exp (θ * (g x - ∫ y, g y ∂μ)) ∂μ ≤ exp (θ ^ 2 * ∫ x, g x ^ 2 ∂μ) := by
  have h2 : MemLp g 2 μ := MemLp.of_bound hg.aestronglyMeasurable b (.of_forall hb)
  have i1 := h2.integrable one_le_two
  have i2 := h2.integrable_sq
  set e := ∫ y, g y ∂μ
  have he : |e| ≤ b := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (.of_forall hb)
    simpa using this
  have hy (x : ℝ) : |θ * (g x - e)| ≤ 1 := by
    rw [abs_mul]
    have : |g x - e| ≤ 2 * b := (abs_sub _ _).trans (by linarith [hb x])
    nlinarith [abs_nonneg θ, mul_le_mul_of_nonneg_left this (abs_nonneg θ)]
  have h3 (x : ℝ) : exp (θ * (g x - e)) ≤ 1 + θ * (g x - e) + (θ * (g x - e)) ^ 2 := by
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hy x))).2
    linarith
  have i3 : Integrable (fun x => (g x - e) ^ 2) μ := (h2.sub (memLp_const e)).integrable_sq
  have i4 : Integrable (fun x => 1 + θ * (g x - e)) μ :=
    (integrable_const _).add ((i1.sub (integrable_const _)).const_mul _)
  have i5 : Integrable (fun x => (θ * (g x - e)) ^ 2) μ := by
    simp_rw [mul_pow]; exact i3.const_mul _
  have i6 : Integrable (fun x => exp (θ * (g x - e))) μ := by
    refine Integrable.of_bound (by fun_prop) (exp 1) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hy x))
  calc _ ≤ ∫ x, (1 + θ * (g x - e) + (θ * (g x - e)) ^ 2) ∂μ := integral_mono i6 (i4.add i5) h3
    _ = 1 + θ ^ 2 * ((∫ x, g x ^ 2 ∂μ) - e ^ 2) := by
      have k : ∫ x, (g x - e) ^ 2 ∂μ = (∫ x, g x ^ 2 ∂μ) - e ^ 2 := by
        have i7 : Integrable (fun x => g x ^ 2 - 2 * e * g x) μ := i2.sub (i1.const_mul _)
        calc _ = ∫ x, (g x ^ 2 - 2 * e * g x + e ^ 2) ∂μ := by congr 1; ext; ring
          _ = _ := by
            rw [integral_add i7 (integrable_const _), integral_sub i2 (i1.const_mul _),
              integral_const_mul]
            simp only [integral_const, probReal_univ, one_smul]
            change _ - 2 * e * e + _ = _
            ring
      have k2 : ∫ x, (g x - e) ∂μ = 0 := by
        rw [integral_sub i1 (integrable_const _)]; simp [e]
      have i8 : Integrable (fun x => θ * (g x - e)) μ := (i1.sub (integrable_const _)).const_mul _
      rw [integral_add i4 i5, integral_add (integrable_const _) i8, integral_const_mul, k2]
      simp_rw [mul_pow]
      rw [integral_const_mul, k]; simp
    _ ≤ 1 + θ ^ 2 * ∫ x, g x ^ 2 ∂μ := by 
      nlinarith [mul_nonneg (sq_nonneg θ) (sq_nonneg e)]
    _ ≤ _ := by linarith [Real.add_one_le_exp (θ ^ 2 * ∫ x, g x ^ 2 ∂μ)]

/-- **The tail bound**, one side. -/
theorem UnitDensity.sum_tail_one (hf : UnitDensity f f') {g : ℝ → ℝ} (hg : Measurable g)
    {b θ : ℝ} (hb : ∀ x, |g x| ≤ b) (h0 : 0 ≤ θ) (hθ : 2 * θ * b ≤ 1) (n : ℕ) (r : ℝ) :
    (sampleLaw f n).real {X | r ≤ (∑ i, g (X i)) - n * ∫ x, f x * g x} ≤
      exp (n * θ ^ 2 * (∫ x, f x * g x ^ 2) - θ * r) := by
  have hp := hf.isProbability
  set μ := volume.withDensity fun x => ENNReal.ofReal (f x)
  have hs := hf.isProbability_sample n
  set e := ∫ x, f x * g x
  have he : ∫ x, g x ∂μ = e := hf.integral_law g
  have hsum (X : Fin n → ℝ) : (∑ i, g (X i)) - n * e = ∑ i, (g (X i) - e) := by
    rw [Finset.sum_sub_distrib]; simp
  have hi : Integrable (fun X : Fin n → ℝ => exp (θ * ((∑ i, g (X i)) - n * e))) (sampleLaw f n) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
      (exp (θ * (n * b + |n * e|))) (.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ h0)
    have h1 : ∑ i, g (X i) ≤ n * b := by
      refine (Finset.sum_le_card_nsmul _ _ b fun i _ => (le_abs_self _).trans (hb _)).trans ?_
      simp
    linarith [neg_abs_le (n * e)]
  refine (measure_ge_le_exp_mul_mgf r h0 hi).trans ?_
  have h1 : mgf (fun X : Fin n → ℝ => (∑ i, g (X i)) - n * e) (sampleLaw f n) θ =
      (∫ x, exp (θ * (g x - e)) ∂μ) ^ n := by
    rw [mgf]
    simp_rw [hsum, Finset.mul_sum, Real.exp_sum]
    have := integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (f := fun x => exp (θ * (g x - e)))
    rw [Fintype.card_fin] at this
    exact this
  have h2 := exp_moment_le (μ := μ) hg (θ := θ) hb (by rwa [abs_of_nonneg h0])
  rw [he, hf.integral_law fun x => g x ^ 2] at h2
  rw [h1]
  calc _ ≤ exp (-θ * r) * (exp (θ ^ 2 * ∫ x, f x * g x ^ 2)) ^ n := by
        gcongr
    _ = _ := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

/-- **The tail bound**, two sides. -/
theorem UnitDensity.sum_tail (hf : UnitDensity f f') {g : ℝ → ℝ} (hg : Measurable g)
    {b θ : ℝ} (hb : ∀ x, |g x| ≤ b) (h0 : 0 ≤ θ) (hθ : 2 * θ * b ≤ 1) (n : ℕ) (r : ℝ) :
    (sampleLaw f n).real {X | r ≤ |(∑ i, g (X i)) - n * ∫ x, f x * g x|} ≤
      2 * exp (n * θ ^ 2 * (∫ x, f x * g x ^ 2) - θ * r) := by
  have := hf.isProbability_sample n
  have h1 := hf.sum_tail_one hg hb h0 hθ n r
  have h2 := hf.sum_tail_one hg.neg (fun x => by simpa using hb x) h0 hθ n r
  simp only [Pi.neg_apply, mul_neg, integral_neg, Finset.sum_neg_distrib, neg_sq] at h2
  refine (measureReal_mono (s₂ := {X | r ≤ (∑ i, g (X i)) - n * ∫ x, f x * g x} ∪
    {X | r ≤ -(∑ i, g (X i)) - -(n * ∫ x, f x * g x)}) fun X hX => ?_).trans
    ((measureReal_union_le _ _).trans (by linarith))
  rcases le_abs.mp hX.out with h | h
  · exact .inl h
  · exact .inr (by rw [mem_ofPred_eq]; linarith)

end OracleCount.RegularSecond
