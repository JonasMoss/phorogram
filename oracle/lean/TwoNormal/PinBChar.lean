module

public import TwoNormal.TieBin
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# The characteristic function of a binomial number

`bin_char`: it tends to that of the normal law if the variance converges and the size of one trial
tends to 0. The chance `q` of a success may depend on the number of trials.
-/

open Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal
open Complex (I)

theorem unit_exp {u : ℝ} (hu : |u| ≤ 1) :
    ‖Complex.exp (u * I) - (1 + u * I - u ^ 2 / 2)‖ ≤ |u| ^ 3 := by
  have hn : ‖(u : ℂ) * I‖ = |u| := by simp
  have h := Complex.exp_bound (x := u * I) (by rwa [hn]) (n := 3) (by norm_num)
  rw [hn] at h
  have e : ∑ m ∈ Finset.range 3, ((u : ℂ) * I) ^ m / m.factorial = 1 + u * I - u ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, Complex.I_sq, Nat.factorial]
    push_cast; ring
  rw [e] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num [Nat.factorial]

/-- One centred trial. -/
def trial (q s : ℝ) : ℂ :=
  (1 - q) * Complex.exp ((-(q * s) : ℝ) * I) + q * Complex.exp (((1 - q) * s : ℝ) * I)

theorem trial_norm {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (s : ℝ) : ‖trial q s‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  have e : (1 : ℂ) - q = ((1 - q : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, e,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (sub_nonneg.2 h1)]
  linarith

theorem trial_near {q s : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hs : |s| ≤ 1) :
    ‖trial q s - (Real.exp (-(q * (1 - q) * s ^ 2 / 2)) : ℝ)‖ ≤ 2 * (q * (1 - q)) * |s| ^ 3 := by
  have h2 := sub_nonneg.2 h1
  have hs0 := abs_nonneg s
  set v := q * (1 - q)
  have hv : 0 ≤ v := mul_nonneg h0 h2
  have hv1 : v ≤ 1 := by nlinarith
  have a1 : |-(q * s)| = q * |s| := by rw [abs_neg, abs_mul, abs_of_nonneg h0]
  have a2 : |(1 - q) * s| = (1 - q) * |s| := by rw [abs_mul, abs_of_nonneg h2]
  have r1 := unit_exp (u := -(q * s)) (by rw [a1]; nlinarith)
  have r2 := unit_exp (u := (1 - q) * s) (by rw [a2]; nlinarith)
  rw [a1] at r1
  rw [a2] at r2
  set y := v * s ^ 2 / 2
  have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ hs0 hs
  have hy : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    have : v * s ^ 2 ≤ 1 := (mul_le_of_le_one_right hv hs2).trans hv1
    simp only [y]; linarith
  have r3 := Real.norm_exp_sub_one_sub_id_le (x := -y) (by rwa [norm_neg, Real.norm_of_nonneg hy])
  rw [norm_neg, Real.norm_of_nonneg hy, Real.norm_eq_abs] at r3
  have hs3 : s ^ 4 ≤ |s| ^ 3 := by
    rw [show s ^ 4 = |s| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
    exact pow_le_pow_of_le_one hs0 hs (by norm_num)
  have hy2 : y ^ 2 ≤ v * |s| ^ 3 := by
    have e : y ^ 2 = v * (v * s ^ 4) / 4 := by simp only [y]; ring
    have : v * s ^ 4 ≤ |s| ^ 3 := (mul_le_of_le_one_left (by positivity) hv1).trans hs3
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left this hv, pow_nonneg hs0 3]
  have e : trial q s - (Real.exp (-y) : ℝ) =
      (1 - q : ℝ) * (Complex.exp ((-(q * s) : ℝ) * I) -
        (1 + (-(q * s) : ℝ) * I - (-(q * s) : ℝ) ^ 2 / 2)) +
      (q : ℝ) * (Complex.exp (((1 - q) * s : ℝ) * I) - (1 + ((1 - q) * s : ℝ) * I -
        ((1 - q) * s : ℝ) ^ 2 / 2)) - ((Real.exp (-y) - 1 - -y : ℝ) : ℂ) := by
    simp only [trial, y, v]; push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg h0, Real.norm_of_nonneg h2, Real.norm_eq_abs]
  have b1 := mul_le_mul_of_nonneg_left r1 h2
  have b2 := mul_le_mul_of_nonneg_left r2 h0
  have b3 : (1 - q) * (q * |s|) ^ 3 + q * ((1 - q) * |s|) ^ 3 ≤ v * |s| ^ 3 := by
    have e : (1 - q) * (q * |s|) ^ 3 + q * ((1 - q) * |s|) ^ 3 = v * |s| ^ 3 * (1 - 2 * v) := by
      simp only [v]; ring
    rw [e]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  linarith

theorem pow_near {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 := mul_le_of_le_one_left (norm_nonneg (a - b)) (pow_le_one₀ (norm_nonneg a) ha (n := n))
    have h2 := mul_le_of_le_one_right (norm_nonneg (a ^ n - b ^ n)) hb
    push_cast; linarith

/-- The characteristic function of the centred number is a power. -/
theorem trial_pow (q s : ℝ) (n : ℕ) :
    binMean q n (fun a => Complex.exp ((s * ((a : ℝ) - n * q) : ℝ) * I)) = trial q s ^ n := by
  have key (A z : ℂ) (n : ℕ) : binMean q n (fun a => A * z ^ a) = A * (1 - q + q * z) ^ n := by
    induction n generalizing A with
    | zero => simp [binMean]
    | succ n ih =>
      have e : (fun j : ℕ => A * z ^ (j + 1)) = fun j => (A * z) * z ^ j := by
        funext j; ring
      rw [binMean_succ, ih, e, ih, Complex.real_smul, Complex.real_smul]
      push_cast; ring
  have e : (fun a : ℕ => Complex.exp ((s * ((a : ℝ) - n * q) : ℝ) * I)) =
      fun a => Complex.exp ((-(q * s) : ℝ) * I) ^ n * Complex.exp (s * I) ^ a := by
    funext a
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [e, key, ← mul_pow, trial]
  congr 1
  have e2 : Complex.exp (((1 - q) * s : ℝ) * I) =
      Complex.exp ((-(q * s) : ℝ) * I) * Complex.exp (s * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e2]; ring

/-- **The limit of the characteristic functions.** -/
theorem bin_char {N : ℕ → ℕ} {q c β : ℕ → ℝ} {V b : ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    (hc : Tendsto c atTop (𝓝 0))
    (hV : Tendsto (fun i => N i * (q i * (1 - q i)) * c i ^ 2) atTop (𝓝 V))
    (hβ : Tendsto β atTop (𝓝 b)) (t : ℝ) :
    Tendsto (fun i => binMean (q i) (N i) fun a =>
      Complex.exp ((t * (c i * ((a : ℝ) - N i * q i) + β i) : ℝ) * I)) atTop
      (𝓝 (Complex.exp ((t * b : ℝ) * I) * (Real.exp (-(V * t ^ 2 / 2)) : ℝ))) := by
  have hs : Tendsto (fun i => t * c i) atTop (𝓝 0) := by simpa using hc.const_mul t
  have e (i : ℕ) : binMean (q i) (N i) (fun a =>
      Complex.exp ((t * (c i * ((a : ℝ) - N i * q i) + β i) : ℝ) * I)) =
      Complex.exp ((t * β i : ℝ) * I) * trial (q i) (t * c i) ^ N i := by
    have key (A : ℂ) (n : ℕ) (r : ℝ) (Φ : ℕ → ℂ) : binMean r n (fun a => A * Φ a) =
        A * binMean r n Φ := by
      induction n generalizing Φ with
      | zero => rfl
      | succ n ih =>
        rw [binMean_succ, binMean_succ, ih, ih fun j => Φ (j + 1), Complex.real_smul,
          Complex.real_smul, Complex.real_smul, Complex.real_smul]; ring
    rw [← trial_pow, ← key]
    congr 1; funext a
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  refine Tendsto.mul ?_ ?_
  · exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (hβ.const_mul t)).mul_const I)
  have hE : Tendsto (fun i =>
      ((Real.exp (-(q i * (1 - q i) * (t * c i) ^ 2 / 2)) : ℝ) : ℂ) ^ N i) atTop
      (𝓝 (Real.exp (-(V * t ^ 2 / 2)) : ℝ)) := by
    have h2 := (((hV.mul_const (t ^ 2)).div_const 2).neg).rexp
    refine ((Complex.continuous_ofReal.tendsto _).comp h2).congr fun i => ?_
    simp only [Function.comp]
    rw [← Complex.ofReal_pow, ← Real.exp_natCast_mul]
    congr 2; ring
  have hd : Tendsto (fun i => trial (q i) (t * c i) ^ N i -
      ((Real.exp (-(q i * (1 - q i) * (t * c i) ^ 2 / 2)) : ℝ) : ℂ) ^ N i) atTop (𝓝 0) := by
    have hb := ((hV.mul hs.abs).const_mul (2 * t ^ 2))
    rw [abs_zero, mul_zero, mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hs.abs.eventually (ge_mem_nhds (by simp : |(0 : ℝ)| < 1))] with i hi
    have hv := mul_nonneg (h0 i) (sub_nonneg.2 (h1 i))
    refine (pow_near (trial_norm (h0 i) (h1 i) _) ?_ _).trans ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff,
        neg_nonpos]
      positivity
    refine (mul_le_mul_of_nonneg_left (trial_near (h0 i) (h1 i) hi) (Nat.cast_nonneg _)).trans_eq ?_
    have : |t * c i| ^ 3 = t ^ 2 * c i ^ 2 * |t * c i| := by
      rw [pow_succ, sq_abs]; ring
    rw [this]; ring
  simpa using hd.add hE

end TwoNormal
