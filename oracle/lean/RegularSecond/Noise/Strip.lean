module

public import RegularSecond.Noise.Kernel

/-! # The covariance integral over the strip

`quadJ` is the integral of the product of two kernels, rewritten with y = x + t/m. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {K : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ} {F : ℝ}

/-- What is used about the density: bounded, measurable, zero outside [0,1]. -/
structure Flat (f : ℝ → ℝ) (F : ℝ) : Prop where
  meas : Measurable f
  bdd : ∀ x, |f x| ≤ F
  outside : ∀ x ∉ Icc (0:ℝ) 1, f x = 0

theorem Flat.F_nonneg (hf : Flat f F) : 0 ≤ F := (abs_nonneg _).trans (hf.bdd 0)

/-- The product of the two kernels and the density, on the strip. -/
def stripF (K : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ) (m m' : ℕ) (t x : ℝ) : ℝ :=
  ker K a m x (x + t / m) * ker K a m' x (x + t / m) * f x * f (x + t / m)

/-- $m\iint\kappa_m\kappa_{m'}f(x)f(y)\,dy\,dx$. -/
def quadJ (K : ℕ) (a : ℕ → ℝ) (f : ℝ → ℝ) (m m' : ℕ) : ℝ :=
  m * ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ker K a m x y * ker K a m' x y * f x * f y

theorem ker_le (ha : ∀ l, K < l → a l = 0) (m : ℕ) (x y : ℝ) : |ker K a m x y| ≤ coefB K a :=
  coef_le ha _ _ _

theorem stripF_le (ha : ∀ l, K < l → a l = 0) (hf : Flat f F) (m m' : ℕ) (t x : ℝ) :
    |stripF K a f m m' t x| ≤ coefB K a * coefB K a * F * F := by
  have h0 := coefB_nonneg K a
  have h1 := hf.F_nonneg
  unfold stripF
  rw [abs_mul, abs_mul, abs_mul]
  gcongr
  · exact ker_le ha _ _ _
  · exact ker_le ha _ _ _
  · exact hf.bdd _
  · exact hf.bdd _

theorem stripF_measurable (hf : Flat f F) (m m' : ℕ) :
    Measurable fun z : ℝ × ℝ => stripF K a f m m' z.1 z.2 := by
  have h1 : Measurable fun z : ℝ × ℝ => (z.2, z.2 + z.1 / m) := by fun_prop
  have h2 : Measurable fun z : ℝ × ℝ => z.2 + z.1 / m := by fun_prop
  exact ((((ker_measurable K a m).comp h1).mul ((ker_measurable K a m').comp h1)).mul
    (hf.meas.comp measurable_snd)).mul (hf.meas.comp h2)

theorem quadJ_eq (ha : ∀ l, K < l → a l = 0) (hf : Flat f F) {m : ℕ} (hm : 0 < m) (m' : ℕ) :
    quadJ K a f m m' = ∫ t in (-(K + 1 : ℝ))..(K + 1), ∫ x in (0:ℝ)..1, stripF K a f m m' t x := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hK : (-(K + 1 : ℝ)) ≤ K + 1 := by linarith [(K.cast_nonneg : (0:ℝ) ≤ K)]
  have h1 (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      m * ∫ y in (0:ℝ)..1, ker K a m x y * ker K a m' x y * f x * f y =
        ∫ t in (-(K + 1 : ℝ))..(K + 1), stripF K a f m m' t x := by
    let φ (y : ℝ) := ker K a m x y * ker K a m' x y * f x * f y
    have e1 : ∫ y in (0:ℝ)..1, φ y = ∫ y, φ y := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      simp only [φ, hf.outside y hy, mul_zero]
    have e2 : ∫ t in (-(K + 1 : ℝ))..(K + 1), stripF K a f m m' t x = ∫ t, φ (x + t / m) := by
      rw [intervalIntegral.integral_of_le hK, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      by_cases hy : x + t / m ∈ Icc (0:ℝ) 1
      · have : ker K a m x (x + t / m) = 0 := by
          refine ker_far ha hx.1.le hy.1 ?_
          rw [add_sub_cancel_left, abs_div, abs_of_pos hm', mul_div_cancel₀ _ hm'.ne']
          by_contra h
          exact ht (abs_le.mp (not_le.mp h).le)
        simp only [stripF, this, zero_mul]
      · simp only [stripF, hf.outside _ hy, mul_zero]
    have e3 : ∫ t, φ (x + t / m) = m * ∫ y, φ y := by
      rw [Measure.integral_comp_div (fun t => φ (x + t)) (m:ℝ), abs_of_pos hm', smul_eq_mul,
        integral_add_left_eq_self]
    rw [e2, e3, ← e1]
  unfold quadJ
  rw [← intervalIntegral.integral_const_mul]
  have h2 : ∫ x in (0:ℝ)..1, (m * ∫ y in (0:ℝ)..1, ker K a m x y * ker K a m' x y * f x * f y) =
      ∫ x in (0:ℝ)..1, ∫ t in (-(K + 1 : ℝ))..(K + 1), stripF K a f m m' t x := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    exact h1 x hx
  rw [h2]
  simp only [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hK]
  refine integral_integral_swap ?_
  refine Integrable.of_bound (C := coefB K a * coefB K a * F * F) ?_
    (.of_forall fun z => stripF_le ha hf _ _ _ _)
  exact ((stripF_measurable hf m m').comp measurable_swap).aestronglyMeasurable

end OracleCount.RegularSecond.Noise
