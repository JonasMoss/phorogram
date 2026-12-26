module

public import RegularSecond.Noise.SlopeFit

/-! # Variance and covariance of the linear part

$mm'\int(f_m-f)(f_{m'}-f)f$ tends to 0 for two grids far apart and to $\frac1{12}\int f'^2f$ for
one grid. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {v f : ℝ → ℝ} {A C F : ℝ} {ι : Type*} {l : Filter ι}

/-- The scaled covariance of the linear parts. -/
def linJ (f : ℝ → ℝ) (m m' : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, (m * (f x - avg f (1 / m) 0 x)) * (m' * (f x - avg f (1 / m') 0 x)) * f x

theorem linJ_diff (h : Slope v A C) (hp : Prim f v) (hf : Flat f F) {m m' : ℕ} (hm : 0 < m)
    (hm' : 0 < m') : IntervalIntegrable (fun x => v x ^ 2 * f x) volume 0 1 ∧
    |linJ f m m' - ∫ x in (0:ℝ)..1, v x ^ 2 * f x * (Int.fract (m * x) - 1/2) *
      (Int.fract (m' * x) - 1/2)| ≤ F * (A * (1 / √m + 1 / √m') + 6 * C * (1 / √m + 1 / √m')) := by
  have h1 : (0:ℝ) < m := by exact_mod_cast hm
  have h2 : (0:ℝ) < m' := by exact_mod_cast hm'
  have hF := hf.F_nonneg
  have hC := h.pos
  obtain ⟨i1, j1⟩ := fitErr_sq h hp hf.meas hm
  obtain ⟨i2, j2⟩ := fitErr_sq h hp hf.meas hm'
  set s := √(m:ℝ)
  set s' := √(m':ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr h1
  have hs' : 0 < s' := Real.sqrt_pos.mpr h2
  have es : s ^ 2 = m := Real.sq_sqrt h1.le
  have es' : s' ^ 2 = m' := Real.sq_sqrt h2.le
  have iv : IntervalIntegrable (fun x => v x ^ 2) volume 0 1 := h.sq.integrable_sq.intervalIntegrable
  have jv : ∫ x in (0:ℝ)..1, v x ^ 2 = A := by
    rw [intervalIntegral.integral_of_le zero_le_one, h.energy]
  have em (m : ℕ) : Measurable (fitErr f v m) :=
    ((hf.meas.sub (measurable_avg f _)).const_mul _).sub
      (h.meas.mul ((measurable_fract_mul m).sub_const _))
  let b (m : ℕ) (x : ℝ) := Int.fract ((m:ℝ) * x) - 1/2
  have hb (m : ℕ) (x : ℝ) : |b m x| ≤ 1/2 := by
    simp only [b, abs_le]
    constructor <;> linarith [Int.fract_nonneg ((m:ℝ) * x), Int.fract_lt_one ((m:ℝ) * x)]
  have hbm (m : ℕ) : Measurable (b m) := (measurable_fract_mul m).sub_const _
  have iv2 : IntervalIntegrable (fun x => v x ^ 2 * f x) volume 0 1 := by
    refine (iv.const_mul F).mono_fun ((h.meas.pow_const 2).mul hf.meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    simp only [norm_mul, norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hf.bdd x).trans (le_abs_self F)) (abs_nonneg _)
  refine ⟨iv2, ?_⟩
  let E := fitErr f v m
  let E' := fitErr f v m'
  let P (x : ℝ) := F * (v x ^ 2 * (1 / s + 1 / s') + (s + 1) * E x ^ 2 + (s' + 1) * E' x ^ 2)
  have iP : IntervalIntegrable P volume 0 1 :=
    (((iv.mul_const _).add (i1.const_mul _)).add (i2.const_mul _)).const_mul _
  have key (x : ℝ) : |(v x * b m x + E x) * (v x * b m' x + E' x) * f x -
      v x ^ 2 * f x * b m x * b m' x| ≤ P x := by
    have e : (v x * b m x + E x) * (v x * b m' x + E' x) * f x - v x ^ 2 * f x * b m x * b m' x =
      f x * (b m x * (v x * E' x) + b m' x * (v x * E x) + E x * E' x) := by ring
    have am (r y z : ℝ) (hr : 0 < r) : |y * z| ≤ y ^ 2 * (1 / r) + r * z ^ 2 := by
      have h3 : 0 ≤ (|y| - r * |z|) ^ 2 / r := by positivity
      have h4 : (|y| - r * |z|) ^ 2 / r = y ^ 2 * (1 / r) + r * z ^ 2 - 2 * |y * z| := by
        rw [abs_mul, ← sq_abs y, ← sq_abs z]; field_simp; ring
      have := abs_nonneg (y * z)
      linarith
    have t1 : |b m x * (v x * E' x)| ≤ v x ^ 2 * (1 / s') + s' * E' x ^ 2 := by
      rw [abs_mul]
      nlinarith [hb m x, am s' (v x) (E' x) hs', abs_nonneg (v x * E' x), abs_nonneg (b m x)]
    have t2 : |b m' x * (v x * E x)| ≤ v x ^ 2 * (1 / s) + s * E x ^ 2 := by
      rw [abs_mul]
      nlinarith [hb m' x, am s (v x) (E x) hs, abs_nonneg (v x * E x), abs_nonneg (b m' x)]
    have t3 : |E x * E' x| ≤ E x ^ 2 + E' x ^ 2 := by simpa using am 1 (E x) (E' x) one_pos
    rw [e, abs_mul]
    refine mul_le_mul (hf.bdd x) ?_ (abs_nonneg _) hF
    refine (abs_add_three _ _ _).trans ?_
    linarith
  have hmP {g : ℝ → ℝ} (hg : Measurable g) (hgb : ∀ x, |g x - v x ^ 2 * f x * b m x * b m' x| ≤ P x)
      (hg2 : Measurable fun x => v x ^ 2 * f x * b m x * b m' x) :
      IntervalIntegrable (fun x => g x - v x ^ 2 * f x * b m x * b m' x) volume 0 1 :=
    iP.mono_fun (hg.sub hg2).aestronglyMeasurable
      (.of_forall fun x => (hgb x).trans (le_abs_self _))
  have m2 : Measurable fun x => v x ^ 2 * f x * b m x * b m' x :=
    (((h.meas.pow_const 2).mul hf.meas).mul (hbm m)).mul (hbm m')
  have m1 : Measurable fun x => (v x * b m x + E x) * (v x * b m' x + E' x) * f x :=
    (((h.meas.mul (hbm m)).add (em m)).mul ((h.meas.mul (hbm m')).add (em m'))).mul hf.meas
  have i3 := hmP m1 key m2
  have i4 : IntervalIntegrable (fun x => v x ^ 2 * f x * b m x * b m' x) volume 0 1 := by
    refine iv2.mono_fun m2.aestronglyMeasurable (.of_forall fun x => ?_)
    beta_reduce
    rw [mul_assoc, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_mul]
    nlinarith [hb m x, hb m' x, norm_nonneg (b m x), norm_nonneg (b m' x), norm_eq_abs (b m x),
      norm_eq_abs (b m' x)]
  have e1 : linJ f m m' - (∫ x in (0:ℝ)..1, v x ^ 2 * f x * b m x * b m' x) =
      ∫ x in (0:ℝ)..1, ((v x * b m x + E x) * (v x * b m' x + E' x) * f x -
        v x ^ 2 * f x * b m x * b m' x) := by
    have i5 := i3.add i4
    rw [intervalIntegral.integral_sub (by simpa using i5) i4, linJ]
    congr 2; ext x
    simp only [E, E', fitErr, b]; ring
  change |linJ f m m' - ∫ x in (0:ℝ)..1, v x ^ 2 * f x * b m x * b m' x| ≤ _
  rw [e1]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (f := fun x => (v x * b m x + E x) * (v x * b m' x + E' x) * f x -
      v x ^ 2 * f x * b m x * b m' x) (.of_forall fun x _ => key x) iP).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((iv.mul_const _).add (i1.const_mul _)) (i2.const_mul _),
    intervalIntegral.integral_add (iv.mul_const _) (i1.const_mul _),
    intervalIntegral.integral_mul_const, jv, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have k (r : ℝ) (hr : 1 ≤ r) : (r + 1) * (3 * C / r ^ 2) ≤ 6 * C * (1 / r) := by
    have hr0 : 0 < r := by linarith
    rw [mul_div_assoc', mul_one_div, div_le_div_iff₀ (by positivity) hr0]
    nlinarith [mul_nonneg (mul_nonneg hC hr0.le) (sub_nonneg.mpr hr)]
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hs1' : 1 ≤ s' := Real.one_le_sqrt.mpr (by exact_mod_cast hm')
  have k1 := (mul_le_mul_of_nonneg_left j1 (by linarith : 0 ≤ s + 1)).trans
    ((by rw [← es] : (s + 1) * (3 * C / m) ≤ (s + 1) * (3 * C / s ^ 2)).trans (k s hs1))
  have k2 := (mul_le_mul_of_nonneg_left j2 (by linarith : 0 ≤ s' + 1)).trans
    ((by rw [← es'] : (s' + 1) * (3 * C / m') ≤ (s' + 1) * (3 * C / s' ^ 2)).trans (k s' hs1'))
  refine mul_le_mul_of_nonneg_left ?_ hF
  linarith

/-- The error in `linJ_diff` vanishes. -/
theorem linJ_err {m m' : ι → ℕ} (hm : Tendsto m l atTop) (hm' : Tendsto m' l atTop) (F A C : ℝ) :
    Tendsto (fun i => F * (A * (1 / √(m i : ℝ) + 1 / √(m' i : ℝ)) +
      6 * C * (1 / √(m i : ℝ) + 1 / √(m' i : ℝ)))) l (𝓝 0) := by
  have h (m : ι → ℕ) (hm : Tendsto m l atTop) : Tendsto (fun i => 1 / √(m i : ℝ)) l (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)).inv_tendsto_atTop
  have h1 := (h m hm).add (h m' hm')
  simpa using ((h1.const_mul A).add (h1.const_mul (6 * C))).const_mul F

theorem saw_le (x : ℝ) : |max (-1) (min x 1) - 1/2| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [le_max_left (-1) (min x 1), max_le (by norm_num : (-1:ℝ) ≤ 1) (min_le_right x 1)]

theorem saw_fract (x : ℝ) : max (-1) (min (Int.fract x) 1) - 1/2 = Int.fract x - 1/2 := by
  rw [min_eq_left (Int.fract_lt_one x).le, max_eq_right (by linarith [Int.fract_nonneg x])]

theorem saw_unit {x : ℝ} (hx : x ∈ uIcc (0:ℝ) 1) : max (-1) (min x 1) - 1/2 = x - 1/2 := by
  rw [uIcc_of_le zero_le_one] at hx
  rw [min_eq_left hx.2, max_eq_right (by linarith [hx.1])]

/-- Two grids far apart. -/
theorem linJ_far (h : Slope v A C) (hp : Prim f v) (hf : Flat f F) {m m' : ι → ℕ}
    (hm : Tendsto m l atTop) (hm' : Tendsto m' l atTop)
    (hfr : Free l (fun i => (m i : ℤ)) (fun i => (m' i : ℤ))) :
    Tendsto (fun i => linJ f (m i) (m' i)) l (𝓝 0) := by
  have iv := (linJ_diff h hp hf (m := 1) (m' := 1) one_pos one_pos).1
  have h1 := equidist hfr iv (g := fun x => max (-1) (min x 1) - 1/2)
    (g' := fun x => max (-1) (min x 1) - 1/2) (by fun_prop) (by fun_prop) saw_le saw_le
  have h0 : ∫ x in (0:ℝ)..1, (max (-1) (min x 1) - 1/2) = 0 := by
    rw [intervalIntegral.integral_congr fun x hx => saw_unit hx,
      intervalIntegral.integral_sub (by simp) (by simp), integral_id]
    norm_num
  simp only [saw_fract, Int.cast_natCast] at h1
  rw [h0, mul_zero] at h1
  have h2 : Tendsto (fun i => linJ f (m i) (m' i) - ∫ x in (0:ℝ)..1, v x ^ 2 * f x *
      (Int.fract (m i * x) - 1/2) * (Int.fract (m' i * x) - 1/2)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (linJ_err hm hm' F A C)
    filter_upwards [hm.eventually_ge_atTop 1, hm'.eventually_ge_atTop 1] with i a b
    exact (linJ_diff h hp hf a b).2
  simpa using h2.add h1

/-- One grid. -/
theorem linJ_same (h : Slope v A C) (hp : Prim f v) (hf : Flat f F) {m : ι → ℕ}
    (hm : Tendsto m l atTop) :
    Tendsto (fun i => linJ f (m i) (m i)) l (𝓝 ((∫ x in (0:ℝ)..1, v x ^ 2 * f x) / 12)) := by
  have iv := (linJ_diff h hp hf (m := 1) (m' := 1) one_pos one_pos).1
  have h1 := equidist (free_square hm) iv (g := fun x => (max (-1) (min x 1) - 1/2) ^ 2)
    (g' := fun _ => 1) (B := 4) (by fun_prop) (by fun_prop)
    (fun x => by rw [abs_pow]; nlinarith [saw_le x, abs_nonneg (max (-1) (min x 1) - 1/2)])
    (fun x => by norm_num)
  have h0 : ∫ x in (0:ℝ)..1, (max (-1) (min x 1) - 1/2) ^ 2 = 1/12 := by
    rw [intervalIntegral.integral_congr (g := fun x => (x - 1/2) ^ 2)
      fun x hx => by simp only [saw_unit hx],
      intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) (1/2), integral_pow]
    norm_num
  simp only [saw_fract, Int.cast_natCast] at h1
  rw [h0, intervalIntegral.integral_const] at h1
  have h2 : Tendsto (fun i => linJ f (m i) (m i) - ∫ x in (0:ℝ)..1, v x ^ 2 * f x *
      (Int.fract (m i * x) - 1/2) * (Int.fract (m i * x) - 1/2)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (linJ_err hm hm F A C)
    filter_upwards [hm.eventually_ge_atTop 1] with i a
    exact (linJ_diff h hp hf a a).2
  convert! h2.add h1 using 2 with i
  · simp only [mul_one, pow_two, mul_assoc]; ring
  · simp; ring

end OracleCount.RegularSecond.Noise
