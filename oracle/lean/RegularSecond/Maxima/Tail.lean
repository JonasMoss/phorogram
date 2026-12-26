module

public import RegularSecond.Maxima.Interface

/-! # Tails from the moment generating function

The lower tail needs no tilted moments: in $Ee^{\theta X}$ the parts with $X<x$ and with $X>y$ are
each at most a quarter, by the upper bounds for the moment generating function at x and y. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Maxima

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Chernoff. -/
theorem upper_tail {X : Ω → ℝ} {θ x B : ℝ} (h0 : 0 ≤ θ)
    (hi : Integrable (fun w => exp (θ * X w)) P) (hB : ∫ w, exp (θ * X w) ∂P ≤ exp B) :
    P.real {w | x ≤ X w} ≤ exp (B - θ * x) := by
  have h := measure_ge_le_exp_mul_mgf (μ := P) (X := X) x h0 hi
  refine h.trans ?_
  rw [sub_eq_neg_add, exp_add, neg_mul]
  exact mul_le_mul_of_nonneg_left hB (exp_pos _).le

/-- The pointwise split behind the lower tail. -/
theorem split_exp {X x y θ : ℝ} (hx : x ≤ θ) (hy : θ ≤ y) (h0 : 0 ≤ θ) :
    exp (θ * X) ≤ exp ((θ - x) * x) * exp (x * X) + exp (-((y - θ) * y)) * exp (y * X) +
      exp (θ * y) * {z | x ≤ z}.indicator 1 X := by
  have a1 := exp_pos ((θ - x) * x + x * X)
  have a2 := exp_pos (-((y - θ) * y) + y * X)
  have a3 := exp_pos (θ * y)
  rw [← exp_add, ← exp_add]
  by_cases h1 : x ≤ X
  · rw [indicator_of_mem (by exact h1), Pi.one_apply, mul_one]
    rcases le_total X y with h2 | h2
    · have : exp (θ * X) ≤ exp (θ * y) := exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 h0)
      linarith
    · have : exp (θ * X) ≤ exp (-((y - θ) * y) + y * X) :=
        exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 h2)])
      linarith
  · rw [indicator_of_notMem (by exact h1), mul_zero, add_zero]
    have : exp (θ * X) ≤ exp ((θ - x) * x + x * X) :=
      exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 (not_le.1 h1).le)])
    linarith

theorem quarter {a : ℝ} (ha : a ≤ -(3/2)) : exp a ≤ 1/4 := by
  have h1 : exp a ≤ exp (-(3/2)) := exp_le_exp.2 ha
  have h2 : exp (-(3/2)) * exp (3/2) = 1 := by rw [← exp_add]; norm_num
  have h3 : (4:ℝ) ≤ exp (3/2) := by
    have := quadratic_le_exp_of_nonneg (x := 3/2) (by norm_num)
    have h4 : exp (3/2) = exp (1/2) * exp 1 := by rw [← exp_add]; norm_num
    have h5 := quadratic_le_exp_of_nonneg (x := 1/2) (by norm_num)
    nlinarith [exp_one_gt_d9, exp_pos (1/2 : ℝ)]
  nlinarith [exp_pos (-(3/2) : ℝ)]

/-- **Lower tail of one variable** from Gaussian bounds on the moment generating function. -/
theorem lower_tail {X : Ω → ℝ} (hX : Measurable X) {x s η : ℝ} (hx : 0 < x) (hs : 0 < s)
    (hs1 : s ≤ 1) (hη0 : 0 ≤ η) (hη : 52 * η ≤ s ^ 2) (hsx : 4 ≤ (s * x) ^ 2)
    (hi : ∀ θ, 0 ≤ θ → θ ≤ 3 * x → Integrable (fun w => exp (θ * X w)) P)
    (hl : ∀ θ, 0 ≤ θ → θ ≤ 3 * x → exp ((1 - η) * θ ^ 2 / 2) ≤ ∫ w, exp (θ * X w) ∂P)
    (hu : ∀ θ, 0 ≤ θ → θ ≤ 3 * x → ∫ w, exp (θ * X w) ∂P ≤ exp ((1 + η) * θ ^ 2 / 2)) :
    1/2 * exp (-(x ^ 2 * (1/2 + 5 * s))) ≤ P.real {w | x ≤ X w} := by
  have hsx' : 0 < s * x := mul_pos hs hx
  have hxx : s * x ≤ x := by nlinarith
  set θ := (1 + s) * x with hθ
  set y := (1 + 2 * s) * x with hy
  have h1 : x ≤ θ := by nlinarith
  have h2 : θ ≤ y := by nlinarith
  have h3 : y ≤ 3 * x := by nlinarith
  have h0 : 0 ≤ θ := hx.le.trans h1
  have hηx : 52 * (η * x ^ 2) ≤ (s * x) ^ 2 := by nlinarith [sq_nonneg x]
  have hηθ : η * θ ^ 2 ≤ 4 * (η * x ^ 2) := by
    have : θ ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    nlinarith
  have hηy : η * y ^ 2 ≤ 9 * (η * x ^ 2) := by
    have : y ^ 2 ≤ 9 * x ^ 2 := by nlinarith
    nlinarith
  have hηp : 0 ≤ η * x ^ 2 := by positivity
  have hS : MeasurableSet {w | x ≤ X w} := measurableSet_le measurable_const hX
  have ia := (hi x hx.le (by linarith)).const_mul (exp ((θ - x) * x))
  have ib := (hi y (h0.trans h2) h3).const_mul (exp (-((y - θ) * y)))
  have ic : Integrable ({w | x ≤ X w}.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1:ℝ)).indicator hS
  have iab : Integrable (fun w => exp ((θ - x) * x) * exp (x * X w) +
      exp (-((y - θ) * y)) * exp (y * X w)) P := ia.add ib
  have key : ∫ w, exp (θ * X w) ∂P ≤ exp ((θ - x) * x) * ∫ w, exp (x * X w) ∂P +
      exp (-((y - θ) * y)) * ∫ w, exp (y * X w) ∂P + exp (θ * y) * P.real {w | x ≤ X w} := by
    rw [← integral_indicator_one hS, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_add ia ib, ← integral_add iab (ic.const_mul _)]
    refine integral_mono (hi θ h0 (h2.trans h3)) (iab.add (ic.const_mul _)) fun w => ?_
    exact split_exp (X := X w) h1 h2 h0
  set M := exp ((1 - η) * θ ^ 2 / 2)
  have hM : 0 < M := exp_pos _
  have pa : exp ((θ - x) * x) * ∫ w, exp (x * X w) ∂P ≤ 1/4 * M := by
    refine (mul_le_mul_of_nonneg_left (hu x hx.le (by linarith)) (exp_pos _).le).trans ?_
    have : exp ((θ - x) * x) * exp ((1 + η) * x ^ 2 / 2) =
        exp ((θ - x) * x + (1 + η) * x ^ 2 / 2 - (1 - η) * θ ^ 2 / 2) * M := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [this]
    refine mul_le_mul_of_nonneg_right (quarter ?_) hM.le
    have : (θ - x) * x + (1 + η) * x ^ 2 / 2 - (1 - η) * θ ^ 2 / 2 =
      -((s * x) ^ 2 / 2) + (η * x ^ 2 + η * θ ^ 2) / 2 := by rw [hθ]; ring
    rw [this]; linarith
  have pb : exp (-((y - θ) * y)) * ∫ w, exp (y * X w) ∂P ≤ 1/4 * M := by
    refine (mul_le_mul_of_nonneg_left (hu y (h0.trans h2) h3) (exp_pos _).le).trans ?_
    have : exp (-((y - θ) * y)) * exp ((1 + η) * y ^ 2 / 2) =
        exp (-((y - θ) * y) + (1 + η) * y ^ 2 / 2 - (1 - η) * θ ^ 2 / 2) * M := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [this]
    refine mul_le_mul_of_nonneg_right (quarter ?_) hM.le
    have : -((y - θ) * y) + (1 + η) * y ^ 2 / 2 - (1 - η) * θ ^ 2 / 2 =
      -((s * x) ^ 2 / 2) + (η * y ^ 2 + η * θ ^ 2) / 2 := by rw [hθ, hy]; ring
    rw [this]; linarith
  have hfin : 1/2 * M ≤ exp (θ * y) * P.real {w | x ≤ X w} := by
    linarith [hl θ h0 (h2.trans h3)]
  have hc : exp (θ * y) * (1/2 * exp (-(x ^ 2 * (1/2 + 5 * s)))) ≤ 1/2 * M := by
    have : exp (θ * y) * (1/2 * exp (-(x ^ 2 * (1/2 + 5 * s)))) =
        1/2 * exp (θ * y - x ^ 2 * (1/2 + 5 * s)) := by
      rw [sub_eq_add_neg, exp_add]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)
    have e : θ * y - x ^ 2 * (1/2 + 5 * s) - (1 - η) * θ ^ 2 / 2 =
      -(3 * s * x ^ 2) + 3 / 2 * (s * x) ^ 2 + η * θ ^ 2 / 2 := by rw [hθ, hy]; ring
    have : (s * x) ^ 2 ≤ s * x ^ 2 := by nlinarith [mul_nonneg hs.le (sq_nonneg x)]
    linarith
  exact le_of_mul_le_mul_left (hc.trans hfin) (exp_pos _)

end OracleCount.RegularSecond.Maxima
