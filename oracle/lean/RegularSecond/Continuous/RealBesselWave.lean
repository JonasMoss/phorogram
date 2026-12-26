module
public import RegularSecond.Continuous.RealBessel

/-! # Bessel bound for the centered saw wave at separated real frequencies

For each harmonic its real-frequency synthesis has norm at most 12.
The absolute sum of the Fourier coefficients of the wave is 1/12, so
the resulting bound has constant 1, uniformly in the phases. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol unitVol_int cont_memLp)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
variable {ι : Type*} {ψ : ℝ → ℝ} {S : Finset ι} {μ : ι → ℝ}

open Spline (l2_int wav wav_hasSum cs)

private theorem wave_hasSum (hψ : MemLp ψ 2 unitVol) (u b : ℝ) :
    HasSum (fun k : ℕ => 1 / (k:ℝ) ^ 2 * ∫ t, ψ t * cos (2 * π * k * (u * t - b)) ∂unitVol)
      (-(2 * π ^ 2) * ∫ t, ψ t * wav (u * t - b) ∂unitVol) := by
  have h2 : Summable fun k : ℕ => 1 / (k:ℝ) ^ 2 := Real.summable_one_div_nat_pow.mpr one_lt_two
  have h := hasSum_integral_of_dominated_convergence (μ := unitVol)
    (F := fun (k : ℕ) t => 1 / (k:ℝ) ^ 2 * (ψ t * cos (2 * π * k * (u * t - b))))
    (f := fun t => -(2 * π ^ 2) * (ψ t * wav (u * t - b)))
    (fun k t => 1 / (k:ℝ) ^ 2 * ‖ψ t‖)
    (fun k => by
      have hi : Integrable (fun t => ψ t * cos (2 * π * k * (u * t - b))) unitVol :=
        hψ.integrable_mul (cont_memLp (by fun_prop))
      exact (hi.const_mul _).aestronglyMeasurable)
    (fun k => .of_forall fun t => by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k:ℝ) ^ 2)]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _))
    (.of_forall fun t => h2.mul_right _)
    (by simp_rw [tsum_mul_right]; exact (l2_int hψ).norm.const_mul _)
    (.of_forall fun t => by
      convert (wav_hasSum (u * t - b)).mul_left (ψ t) using 1
      · ext k; ring
      · ring)
  simpa only [integral_const_mul] using h

/-- Uniform over all finite separated families, without an upper cutoff. -/
theorem wave_sum (hψ : MemLp ψ 2 unitVol) (hμ : ∀ i ∈ S, 1 ≤ μ i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |μ i - μ j|) (b : ι → ℝ) :
    ∑ i ∈ S, (∫ t, ψ t * wav (μ i * t - b i) ∂unitVol) ^ 2 ≤ ∫ t, ψ t ^ 2 ∂unitVol := by
  let T := fun i => ∫ t, ψ t * wav (μ i * t - b i) ∂unitVol
  let c := fun (k : ℕ) i => ∫ t, ψ t * cos (2 * π * k * (μ i * t - b i)) ∂unitVol
  let P := ∫ t, ψ t ^ 2 ∂unitVol
  let Q := ∑ i ∈ S, T i ^ 2
  have hP : 0 ≤ P := integral_nonneg fun _ => sq_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : HasSum (fun k : ℕ => 1 / (k:ℝ) ^ 2 * ∑ i ∈ S, T i * c k i) (-(2 * π ^ 2) * Q) := by
    have := hasSum_sum fun i (_ : i ∈ S) => (wave_hasSum hψ (μ i) (b i)).mul_left (T i)
    convert this using 1
    · ext k; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [c]; ring
    · simp only [Q, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [T]; ring
  have h2 (k : ℕ) (hk : 0 < k) : |∑ i ∈ S, T i * c k i| ≤ 12 * (√Q * √P) := by
    let F := fun t => ∑ i ∈ S, T i * cos (2 * π * k * (μ i * t - b i))
    have hF : MemLp F 2 unitVol := cont_memLp (by unfold F; fun_prop)
    have he : ∑ i ∈ S, T i * c k i = ∫ t, ψ t * F t ∂unitVol := by
      have hi (i : ι) : Integrable (fun t => ψ t * (T i * cos (2 * π * k * (μ i * t - b i)))) unitVol :=
        hψ.integrable_mul (cont_memLp (by fun_prop))
      simp only [F, Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => hi i]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold c
      rw [← integral_const_mul]
      congr 1; ext t; ring
    have hb : √(∫ t, F t ^ 2 ∂unitVol) ≤ 12 * √Q := by
      refine sqrt_le_iff.mpr ⟨by positivity, (cos_energy hμ hsep T b hk).trans ?_⟩
      rw [mul_pow, sq_sqrt hQ]
      change 144 * Q ≤ 12 ^ 2 * Q
      norm_num
    rw [he]
    refine (cs hψ hF).trans ((mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)).trans_eq ?_)
    unfold P
    ring
  have h4 : 2 * π ^ 2 * Q ≤ π ^ 2 / 6 * (12 * (√Q * √P)) := by
    have h5 := (hasSum_zeta_two).mul_right (12 * (√Q * √P))
    have h6 := h1.norm_le_of_bounded h5 fun k => ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hQ] at h6
      exact h6
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · simp [hk]
      · exact mul_le_mul_of_nonneg_left (h2 k hk) (by positivity)
  have h5 : Q ≤ √Q * √P := by
    exact le_of_mul_le_mul_left (h4.trans_eq (show _ = (2 * π ^ 2) * (√Q * √P) by ring))
      (by positivity)
  change Q ≤ P
  nlinarith [sq_nonneg (√Q - √P), sq_sqrt hQ, sq_sqrt hP]

end OracleCount.RegularSecond.Continuous
