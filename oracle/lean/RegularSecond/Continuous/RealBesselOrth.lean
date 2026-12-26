module
public import RegularSecond.LineSpline.Few

/-! # Integer cosines with arbitrary phases

Integer frequencies remain orthogonal when each has its own phase.
We use this fact for the integer parts of separated real frequencies,
and for the derivatives with respect to their residual phases. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol unitVol_int cont_memLp)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
variable {ι : Type*} {ψ : ℝ → ℝ} {S : Finset ι} {μ : ι → ℝ}

private theorem period_mean (m : ℤ) (hm : m ≠ 0) (b : ℝ) :
    ∫ x, cos (m * (2 * π) * x + b) ∂unitVol = 0 := by
  have hm' : (m:ℝ) * (2 * π) ≠ 0 := mul_ne_zero (by exact_mod_cast hm) (by positivity)
  have hd (x : ℝ) : HasDerivAt (fun t => sin (m * (2 * π) * t + b) / (m * (2 * π)))
      (cos (m * (2 * π) * x + b)) x := by
    refine (((((hasDerivAt_id' x).const_mul ((m:ℝ) * (2 * π))).add_const b).sin).div_const _).congr_deriv ?_
    simp [mul_div_cancel_right₀ _ hm']
  have hc : Continuous (fun x : ℝ => cos (m * (2 * π) * x + b)) := by fun_prop
  rw [← unitVol_int, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _), mul_one, mul_zero, zero_add, add_comm _ b, sin_add_int_mul_two_pi]
  ring

private theorem cos_orth {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n) (b c : ℝ) :
    ∫ x, cos (m * (2 * π) * x + b) * cos (n * (2 * π) * x + c) ∂unitVol = 0 := by
  have h (x : ℝ) : cos (m * (2 * π) * x + b) * cos (n * (2 * π) * x + c) =
      (cos (((m + n : ℤ):ℝ) * (2 * π) * x + (b + c)) +
       cos (((m - n : ℤ):ℝ) * (2 * π) * x + (b - c))) / 2 := by
    push_cast
    rw [show ((m:ℝ)+n) * (2*π) * x + (b+c) =
      (m * (2*π) * x + b) + (n * (2*π) * x + c) by ring,
      show ((m:ℝ)-n) * (2*π) * x + (b-c) =
      (m * (2*π) * x + b) - (n * (2*π) * x + c) by ring,
      cos_add (m * (2*π) * x + b) (n * (2*π) * x + c), cos_sub]
    ring
  have hi (j : ℤ) (a : ℝ) : Integrable (fun x => cos (j * (2 * π) * x + a)) unitVol :=
    Spline.l2_int (cont_memLp (by fun_prop))
  simp_rw [h]
  rw [integral_div, integral_add (hi _ _) (hi _ _), period_mean _ (by omega),
    period_mean _ (by omega), zero_add, zero_div]

theorem integer_energy (m : ι → ℤ) (hm : ∀ i ∈ S, 0 < m i) (hi : Set.InjOn m S)
    (a b : ι → ℝ) :
    ∫ x, (∑ i ∈ S, a i * cos (m i * (2 * π) * x + b i)) ^ 2 ∂unitVol ≤ ∑ i ∈ S, a i ^ 2 := by
  classical
  let u := fun (i : ι) (x : ℝ) => a i * cos (m i * (2 * π) * x + b i)
  let F := fun x => ∑ i ∈ S, u i x
  have hu (i : ι) : MemLp (u i) 2 unitVol := cont_memLp (by unfold u; fun_prop)
  have hF : MemLp F 2 unitVol := cont_memLp (by unfold F u; fun_prop)
  change (∫ x, F x ^ 2 ∂unitVol) ≤ _
  have e (x : ℝ) : F x ^ 2 = ∑ i ∈ S, u i x * F x := by rw [sq, ← Finset.sum_mul]
  simp_rw [e]
  have h1 (i : ι) : Integrable (fun x => u i x * F x) unitVol := (hu i).integrable_mul hF
  have h2 (i j : ι) : Integrable (fun x => u i x * u j x) unitVol := (hu i).integrable_mul (hu j)
  rw [integral_finsetSum _ fun i _ => h1 i]
  refine Finset.sum_le_sum fun i hsi => ?_
  simp only [F, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => h2 i j,
    Finset.sum_eq_single_of_mem i hsi]
  · simp_rw [← sq]
    refine (integral_mono (hu i).integrable_sq (integrable_const (a i ^ 2)) fun x => ?_).trans_eq ?_
    · simp only [u, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (cos_sq_le_one _)
    · simp [unitVol]
  · intro j hsj hne
    have h0 := cos_orth (hm i hsi) (hm j hsj) (fun h => hne (hi hsi hsj h).symm) (b i) (b j)
    unfold u
    simp_rw [mul_mul_mul_comm (a i) _ (a j)]
    rw [integral_const_mul, h0, mul_zero]

end OracleCount.RegularSecond.Continuous
