module

public import FixedBin.Basic
public import H1Counts.Public
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-! The polynomial law of oracle/note/fixed-bin/README.md, “An explicit degree-six density”.
Bound the two coefficients using rational bounds on √11. The derivative of the density
is bounded below by 1/4, so endpoint values suffice to control the probability clock. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

theorem coeff_bounds : 36/100 < c ∧ c < 3/8 ∧ 0 < d ∧ d < 7/100 := by
  have hl : (33166247903553 : ℝ) / 10^13 ≤ Real.sqrt 11 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hu : Real.sqrt 11 ≤ (33166247903554 : ℝ) / 10^13 :=
    Real.sqrt_le_iff.mpr (by norm_num)
  unfold c d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The density in the affine coordinate `y = 2t - 1`. -/
def f (t : ℝ) : ℝ :=
  let y := 2*t-1
  1 + (y + 4*(1/2-c)*y^3 - 5*d*y^4 + 6*c*y^5 + 7*d*y^6)/8

@[simp] theorem F_zero : F 0 = 0 := by norm_num [F, V]
@[simp] theorem F_one : F 1 = 1 := by norm_num [F, V]

theorem hasDerivAt_F (t : ℝ) : HasDerivAt F (f t) t := by
  have h := hasDerivAt_id' t
  have hy := (h.const_mul 2).sub_const 1
  have hp := (((hy.fun_pow 2).div_const 2).const_add 1).fun_add
    ((hy.fun_pow 4).fun_mul ((hy.const_mul d).const_add c))
  have hv := ((hy.fun_pow 2).const_sub 1).fun_mul hp
  convert h.fun_sub (hv.div_const 16) using 1
  · rfl
  unfold f
  norm_num
  ring

@[fun_prop] theorem continuous_F : Continuous F :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_F t).continuousAt

@[fun_prop] theorem continuous_f : Continuous f := by unfold f; fun_prop

theorem deriv_f (t : ℝ) :
    deriv f t = (1 + (2*t-1)^2 * (12*(1/2-c) - 20*d*(2*t-1)) +
      (2*t-1)^4 * (30*c + 42*d*(2*t-1)))/4 := by
  have hy := ((hasDerivAt_id' t).const_mul 2).sub_const 1
  have h3 := hy.fun_add ((hy.fun_pow 3).const_mul (4*(1/2-c)))
  have h4 := h3.fun_sub ((hy.fun_pow 4).const_mul (5*d))
  have h5 := h4.fun_add ((hy.fun_pow 5).const_mul (6*c))
  have h6 := h5.fun_add ((hy.fun_pow 6).const_mul (7*d))
  convert ((h6.div_const 8).const_add 1).deriv using 1
  · rfl
  norm_num
  ring

theorem deriv_f_lower {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1/4 ≤ deriv f t := by
  obtain ⟨hc, hc', hd, hd'⟩ := coeff_bounds
  have hi : 0 < 12*(1/2-c) - 20*d*(2*t-1) := by
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hd.le]
  have hj : 0 < 30*c + 42*d*(2*t-1) := by nlinarith [mul_nonneg hd.le ht.1]
  rw [deriv_f]
  linarith [mul_nonneg (sq_nonneg (2*t-1)) hi.le,
    mul_nonneg (show 0 ≤ (2*t-1)^4 by positivity) hj.le]

theorem f_strictMonoOn : StrictMonoOn f (Icc (0:ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_f.continuousOn fun _ ht =>
    lt_of_lt_of_le (by norm_num) (deriv_f_lower (interior_subset ht))

theorem f_bounds {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1/2 < f t ∧ f t < 3/2 := by
  obtain ⟨_, hc, hd, hd'⟩ := coeff_bounds
  constructor
  · refine lt_of_lt_of_le ?_ (f_strictMonoOn.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1)
    norm_num [f]
    linarith
  · refine lt_of_le_of_lt (f_strictMonoOn.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2) ?_
    norm_num [f]
    linarith

theorem f_pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < f t :=
  lt_trans (by norm_num) (f_bounds ht).1

theorem prim_eq_F (t : ℝ) : prim f t = F t := by
  unfold prim
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_F x)
    (continuous_f.intervalIntegrable _ _), F_zero, sub_zero]

theorem h1 : H1Density f := by
  have hc : ContDiff ℝ 1 f := by unfold f; fun_prop
  refine ⟨hc.contDiffOn.absolutelyContinuousOnInterval, ?_, fun t ht => (f_pos t ht).le,
    (prim_eq_F 1).trans F_one⟩
  exact ((hc.continuous_deriv (by simp)).pow 2).intervalIntegrable _ _

theorem prim_ext_eq_F {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : prim (ext f) t = F t := by
  rw [← prim_eq_F]
  refine intervalIntegral.integral_congr fun x hx => ext_eq ?_
  rw [uIcc_of_le ht.1] at hx
  exact Icc_subset_Icc_right ht.2 hx

theorem F_strictMonoOn : StrictMonoOn F (Icc (0:ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_F.continuousOn fun x hx => by
    rw [(hasDerivAt_F x).deriv]
    exact f_pos x (interior_subset hx)

/-- The change to the exact probability clock preserves distances up to constants. -/
theorem F_sub_bounds {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |t-s|/2 ≤ |F t-F s| ∧ |F t-F s| ≤ 3*|t-s|/2 := by
  wlog h : s ≤ t generalizing s t
  · rw [abs_sub_comm t, abs_sub_comm (F t)]
    exact this ht hs (le_of_not_ge h)
  rcases h.eq_or_lt with rfl | hst
  · simp
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope F f hst continuous_F.continuousOn
    (fun x _ => hasDerivAt_F x)
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩
  obtain ⟨hl, hh⟩ := f_bounds hu'
  rw [he] at hl hh
  rw [abs_of_pos (sub_pos.mpr hst), abs_of_pos (sub_pos.mpr (F_strictMonoOn hs ht hst))]
  constructor <;> linarith [(lt_div_iff₀ (sub_pos.mpr hst)).mp hl,
    (div_lt_iff₀ (sub_pos.mpr hst)).mp hh]

open Polynomial in
theorem f_degree_six : ∃ p : ℝ[X], p.natDegree = 6 ∧ ∀ t : ℝ, p.eval t = f t := by
  let y : ℝ[X] := C 2 * X - 1
  refine ⟨1 + C (1/8) * (y + C (4*(1/2-c))*y^3 - C (5*d)*y^4 +
    C (6*c)*y^5 + C (7*d)*y^6), ?_, ?_⟩
  · have hd := coeff_bounds.2.2.1
    unfold y
    compute_degree!; positivity
  · intro t
    simp [f, y]
    ring

end OracleCount.FixedBin
