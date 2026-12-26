module

public import TwoNormal.PinMBound
public import TwoNormal.PinSMain
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# The two statistics and their limits

`Stat F h G`: a function `F` of the numbers of observations on both sides and of the gain near the
bump has a quadratic bound, and it tends to `h` at the deviation in the middle, which is 0 after
pinning. `G` is the mean of the limit for a normal deviation. `stat_first` and `stat_second` are the
cases of the mean and the mean square of the number of crossings.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal

/-- A statistic with a quadratic bound, and its limit. -/
structure Stat (F : ℝ → ℕ → ℕ → ℕ → ℝ → ℝ) (h G : ℝ → ℝ) : Prop where
  meas : ∀ d m a b, Measurable (F d m a b)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ d m a b x, 0 < m → a ≤ m → b ≤ m →
    |F d m a b x| ≤ C * (1 + ((a - d) / √m) ^ 2 + ((b - d) / √m) ^ 2)
  lim : ∀ (m a b : ℕ → ℕ) (d x : ℕ → ℝ) (t y : ℝ), Tendsto m atTop atTop →
    Tendsto (fun i => (a i : ℝ) / m i) atTop (𝓝 (1 / 2)) →
    Tendsto (fun i => (b i : ℝ) / m i) atTop (𝓝 (1 / 2)) →
    Tendsto (fun i => ((a i : ℝ) - d i) / √(m i)) atTop (𝓝 t) →
    Tendsto (fun i => ((b i : ℝ) - d i) / √(m i)) atTop (𝓝 (-t)) →
    Tendsto x atTop (𝓝 y) → 4 * t ^ 2 ≠ y →
    Tendsto (fun i => F (d i) (m i) (a i) (b i) (x i)) atTop (𝓝 (h (pin (√y / 2) |t|)))
  cont : Continuous G
  mean : ∀ c, G c = ∫ t, h (pin c |t|) ∂gaussianReal 0 (1 / 4)
  le : ∀ c, |G c| ≤ 4

/-- The mean for the normal law with variance 1/4. -/
theorem mid_mean (f : ℝ → ℝ) :
    ∫ t, f |t| ∂gaussianReal 0 (1 / 4) = ∫ x in Ioi (0 : ℝ), f x * midDensity x := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have e (t : ℝ) : gaussianPDFReal 0 (1 / 4) t • f |t| =
      (fun x => f x * midDensity x / 2) |t| := by
    have h1 : (√(2 * Real.pi * ((1 / 4 : ℝ≥0) : ℝ)))⁻¹ = √(2 / Real.pi) := by
      rw [← Real.sqrt_inv]; congr 1; push_cast; field_simp; norm_num
    rw [gaussianPDFReal, h1, smul_eq_mul]
    simp only [midDensity, sq_abs]
    rw [show -(t - 0) ^ 2 / (2 * ((1 / 4 : ℝ≥0) : ℝ)) = -2 * t ^ 2 by push_cast; ring]
    ring
  have h2 := integral_comp_abs (f := fun x => f x * midDensity x / 2)
  rw [integral_congr_ae (.of_forall e), h2, integral_div]; ring

theorem pin_lt {x t : ℝ} : 4 * t ^ 2 < x ↔ |t| < √x / 2 := by
  rw [lt_div_iff₀ two_pos, Real.lt_sqrt (by positivity), mul_pow, sq_abs]
  constructor <;> intro h <;> linarith

theorem sqrt_le_of {m a : ℕ} (h : a ≤ m) : √(a : ℝ) ≤ √m :=
  Real.sqrt_le_sqrt (by exact_mod_cast h)

/-- The bounds in the unit `√m`. -/
theorem mom_scaled : ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (m a : ℕ), 0 < m → a ≤ m →
    mom 1 a d / √m ≤ C * (1 + |(a - d) / √m|) ∧
    mom 2 a d / m ≤ C * (1 + ((a - d) / √m) ^ 2) ∧
    mom 1 a a / √m ≤ C ∧ mom 2 a a / m ≤ C := by
  obtain ⟨C, hC, H⟩ := mom_bound
  refine ⟨C, hC, fun d m a hm ha => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs := Real.sqrt_pos.2 hm0
  have hs2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
  have ha' : (a : ℝ) ≤ m := by exact_mod_cast ha
  obtain ⟨h1, h2⟩ := H a d
  obtain ⟨h3, h4⟩ := H a a
  simp only [sub_self, abs_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hs, mul_assoc]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [add_mul, abs_div, abs_of_pos hs, div_mul_cancel₀ _ hs.ne', abs_sub_comm, one_mul]
    linarith [sqrt_le_of ha]
  · rw [div_le_iff₀ hm0, mul_assoc]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [add_mul, div_pow, hs2, div_mul_cancel₀ _ hm0.ne', one_mul]
    nlinarith
  · rw [div_le_iff₀ hs]; exact h3.trans (mul_le_mul_of_nonneg_left (sqrt_le_of ha) hC)
  · rw [div_le_iff₀ hm0]; exact h4.trans (mul_le_mul_of_nonneg_left ha' hC)

theorem abs_le_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]

/-- **The mean.** -/
theorem stat_first : Stat (fun d m a b x => firstOf d m a b x / √m) (fun x => 2 * halfMean x)
    pinFirst where
  meas d m a b := (Measurable.ite measurableSet_Ioi measurable_const measurable_const).div_const _
  bound := by
    obtain ⟨C, hC, H⟩ := mom_scaled
    refine ⟨4 * C, by positivity, fun d m a b x hm ha hb => ?_⟩
    obtain ⟨a1, -, a3, -⟩ := H d m a hm ha
    obtain ⟨b1, -, b3, -⟩ := H d m b hm hb
    have g1 := mul_le_mul_of_nonneg_left (abs_le_sq ((a - d) / √m)) hC
    have g2 := mul_le_mul_of_nonneg_left (abs_le_sq ((b - d) / √m)) hC
    have g3 := mul_nonneg hC (sq_nonneg ((a - d) / √m))
    have g4 := mul_nonneg hC (sq_nonneg ((b - d) / √m))
    have p1 := mom_nonneg 1 a a
    have p2 := mom_nonneg 1 b b
    have p3 := mom_nonneg 1 a d
    have p4 := mom_nonneg 1 b d
    unfold firstOf
    split_ifs <;> rw [abs_of_nonneg (by positivity), add_div] <;> linarith
  lim m a b d x t y hm ha hb hd hd' hx hy := by
    have z : Tendsto (fun i => ((a i : ℝ) - a i) / √(m i)) atTop (𝓝 0) := by simp
    have z' : Tendsto (fun i => ((b i : ℝ) - b i) / √(m i)) atTop (𝓝 0) := by simp
    have hT := (hd.pow 2).const_mul 4
    rcases hy.lt_or_gt with h | h
    · have := (mom_limit hm ha z).1.add (mom_limit hm hb z').1
      rw [pin, ite_eq_left (pin_lt.1 h)]
      rw [abs_zero, ← two_mul] at this
      refine this.congr' ?_
      filter_upwards [hT.eventually_lt hx h] with i hi
      rw [firstOf, ite_eq_left hi, add_div]
    · have := (mom_limit hm ha hd).1.add (mom_limit hm hb hd').1
      rw [pin, ite_eq_right fun h' => h.not_gt (pin_lt.2 h')]
      rw [abs_neg, ← two_mul] at this
      refine this.congr' ?_
      filter_upwards [hx.eventually_lt hT h] with i hi
      rw [firstOf, ite_eq_right hi.not_gt, add_div]
  cont := continuous_pinFirst
  mean c := by rw [mid_mean fun t => 2 * halfMean (pin c t)]; rfl
  le c := by
    obtain ⟨h1, h2⟩ := pinFirst_bounds c
    rw [abs_of_nonneg h1]
    refine h2.trans (Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩)

/-- **The mean square.** -/
theorem stat_second : Stat (fun d m a b x => secondOf d m a b x / m)
    (fun x => 2 * halfSecond x + 2 * halfMean x ^ 2) pinSecond where
  meas d m a b := (Measurable.ite measurableSet_Ioi measurable_const measurable_const).div_const _
  bound := by
    obtain ⟨C, hC, H⟩ := mom_scaled
    refine ⟨2 * C + 4 * C ^ 2, by positivity, fun d m a b x hm ha hb => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := H d m a hm ha
    obtain ⟨b1, b2, b3, b4⟩ := H d m b hm hb
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hs := Real.sqrt_pos.2 hm0
    have hs2 : √(m : ℝ) * √m = m := Real.mul_self_sqrt hm0.le
    have e (u v u' v' : ℝ) : (u + v + 2 * (u' * v')) / m =
        u / m + v / m + 2 * (u' / √m * (v' / √m)) := by
      rw [div_mul_div_comm, hs2]; ring
    have p1 := mom_nonneg 1 a a
    have p2 := mom_nonneg 1 b b
    have p3 := mom_nonneg 1 a d
    have p4 := mom_nonneg 1 b d
    have q1 := mom_nonneg 2 a a
    have q2 := mom_nonneg 2 b b
    have q3 := mom_nonneg 2 a d
    have q4 := mom_nonneg 2 b d
    rw [← sq_abs ((a - d) / √m)] at a2 ⊢
    rw [← sq_abs ((b - d) / √m)] at b2 ⊢
    have u0 := abs_nonneg ((a - d) / √m)
    have v0 := abs_nonneg ((b - d) / √m)
    set u := |(a - d) / √m|
    set v := |(b - d) / √m|
    have hu := mul_nonneg hC (sq_nonneg u)
    have hv := mul_nonneg hC (sq_nonneg v)
    have hC2 := sq_nonneg C
    have hu2 := mul_nonneg hC2 (sq_nonneg u)
    have hv2 := mul_nonneg hC2 (sq_nonneg v)
    unfold secondOf
    split_ifs <;> rw [abs_of_nonneg (by positivity), e]
    · have := mul_le_mul a3 b3 (by positivity) hC
      nlinarith
    · have h1 := mul_le_mul a1 b1 (by positivity) (by positivity)
      have h2 : C * (1 + u) * (C * (1 + v)) ≤ C ^ 2 * (2 * (1 + u ^ 2 + v ^ 2)) := by
        rw [show C * (1 + u) * (C * (1 + v)) = C ^ 2 * ((1 + u) * (1 + v)) by ring]
        refine mul_le_mul_of_nonneg_left ?_ hC2
        nlinarith [sq_nonneg (u - 1), sq_nonneg (v - 1), sq_nonneg (u - v)]
      nlinarith
  lim m a b d x t y hm ha hb hd hd' hx hy := by
    have z : Tendsto (fun i => ((a i : ℝ) - a i) / √(m i)) atTop (𝓝 0) := by simp
    have z' : Tendsto (fun i => ((b i : ℝ) - b i) / √(m i)) atTop (𝓝 0) := by simp
    have hT := (hd.pow 2).const_mul 4
    have e (i : ℕ) (u v u' v' : ℝ) : u / m i + v / m i + 2 * (u' / √(m i) * (v' / √(m i))) =
        (u + v + 2 * (u' * v')) / m i := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring
    rcases hy.lt_or_gt with h | h
    · obtain ⟨u1, u2⟩ := mom_limit hm ha z
      obtain ⟨v1, v2⟩ := mom_limit hm hb z'
      have := (u2.add v2).add ((u1.mul v1).const_mul 2)
      rw [pin, ite_eq_left (pin_lt.1 h)]
      rw [abs_zero, ← two_mul, ← sq] at this
      refine this.congr' ?_
      filter_upwards [hT.eventually_lt hx h] with i hi
      rw [secondOf, ite_eq_left hi, e]
    · obtain ⟨u1, u2⟩ := mom_limit hm ha hd
      obtain ⟨v1, v2⟩ := mom_limit hm hb hd'
      have := (u2.add v2).add ((u1.mul v1).const_mul 2)
      rw [pin, ite_eq_right fun h' => h.not_gt (pin_lt.2 h')]
      rw [abs_neg, ← two_mul, ← sq] at this
      refine this.congr' ?_
      filter_upwards [hx.eventually_lt hT h] with i hi
      rw [secondOf, ite_eq_right hi.not_gt, e]
  cont := continuous_pinSecond
  mean c := by
    rw [mid_mean fun t => 2 * halfSecond (pin c t) + 2 * halfMean (pin c t) ^ 2]; rfl
  le c := by
    obtain ⟨h1, h2⟩ := pinSecond_bounds c
    rw [abs_of_nonneg h1]
    linarith [Real.pi_lt_four]

end TwoNormal
