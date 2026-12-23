module

public import GeneralPilot.Series
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Cosine projections and truncated reflected Gaussian kernels -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

/-- Normalized cosine system on the unit interval, including the constant. -/
def cosine (k : ℕ) (x : ℝ) := (if k = 0 then 1 else √2) * cos (k * π * x)

theorem cosine_cont (k : ℕ) : Continuous (cosine k) := by unfold cosine; fun_prop

theorem cos_int_freq (k : ℤ) :
    (∫ x in (0:ℝ)..1, cos (k * π * x)) = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · simp [h]
  have hk : (k:ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast h) pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left cos hk, integral_cos]
  simp [h, sin_int_mul_pi]

theorem cosine_ortho : Series.Ortho cosine := by
  intro j k
  let a := (k:ℤ) + j
  let b := (k:ℤ) - j
  let d (i : ℕ) : ℝ := if i = 0 then 1 else √2
  have e (x : ℝ) : cosine k x * cosine j x = d k * d j / 2 *
      (cos (a * π * x) + cos (b * π * x)) := by
    have ha : (a:ℝ) * π * x = k * π * x + j * π * x := by unfold a; push_cast; ring
    have hb : (b:ℝ) * π * x = k * π * x - j * π * x := by unfold b; push_cast; ring
    rw [ha, hb, cos_add, cos_sub]
    unfold cosine d
    ring
  have hi (l : ℤ) : IntervalIntegrable (fun x => cos (l * π * x)) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => cos (l * π * x))).intervalIntegrable _ _
  unfold Series.coef
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi a) (hi b),
    cos_int_freq, cos_int_freq]
  by_cases h : j = k
  · subst j
    by_cases hk : k = 0
    · simp [hk, d, a, b]; norm_num
    · have ha : a ≠ 0 := by unfold a; omega
      simp [ha, b, d, hk, Real.mul_self_sqrt]
  · have ha : a ≠ 0 := by unfold a; omega
    have hb : b ≠ 0 := by unfold b; omega
    simp [ha, hb, h]

theorem cosine_sq_le (k : ℕ) (x : ℝ) : cosine k x ^ 2 ≤ 2 := by
  rw [cosine, mul_pow]
  split
  · nlinarith [Real.cos_sq_le_one (k * π * x)]
  · rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [Real.cos_sq_le_one (k * π * x)]

/-- All multipliers in [0,1] are allowed, even with a hard cutoff. -/
theorem cosine_good {w : ℕ → ℝ} (hw : ∀ k, w k ∈ Icc (0:ℝ) 1) (m : ℕ) :
    GoodKernel 1 (2 * ((m:ℝ)+1)) (seriesKernel cosine w m) := by
  refine Series.good cosine_cont cosine_ortho hw fun t _ => ?_
  refine (Finset.sum_le_sum (g := fun _ => (2:ℝ)) fun i _ => ?_).trans_eq
    (by simp [mul_comm])
  rw [mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hw i).1 (hw i).2)).trans
    (cosine_sq_le i t)

/-- The simulated reflected Gaussian uses frequencies through ceil(9/(πb))
at bandwidth b = 1/(4J). This definition is the finite spectral version. -/
def gaussCut (J : ℕ) := ⌈36 * (J:ℝ) / π⌉₊

def gaussWeight (J k : ℕ) := Real.exp (-((π * k / (4 * J))^2) / 2)

theorem gaussWeight_mem (J k : ℕ) : gaussWeight J k ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (π * k / (4 * J))])⟩

end OracleCount.GeneralPilot
