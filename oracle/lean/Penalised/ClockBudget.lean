module
public import Penalised.ClockModulus
import Mathlib.Tactic

/-! The clock perturbation budget only uses marginal laws. The process
and the auxiliary Wiener path may be dependent. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def clockBudget (J : ℕ) (d : ℝ) (P : Path) (z : ℝ) :=
  3 * (modulus J d P ^ 2 + d^2 * modulus J J P ^ 2 + d^2 * z^2)

def clockMean (J : ℕ) (d : ℝ) :=
  3 * ((∫ P, modulus J d P ^ 2 ∂wiener) + d^2 * (∫ P, modulus J J P ^ 2 ∂wiener) + d^2)

theorem clockMean_limit (J : ℕ) : Tendsto (clockMean J) (𝓝 0) (𝓝 0) := by
  have hs : Tendsto (fun d : ℝ => d^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun d : ℝ => d) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  unfold clockMean
  simpa using (((modulus_sq_limit J).add
    (hs.mul_const (∫ P, modulus J J P ^ 2 ∂wiener))).add hs).const_mul 3

theorem clockBudget_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} {P : Ω → Path}
    (hW : IsBrownianReal W μ) (hp : HasLaw P wiener μ) (J : ℕ) (d : ℝ) :
    Integrable (fun ω => clockBudget J d (P ω) (W 1 ω)) μ ∧
    (∫ ω, clockBudget J d (P ω) (W 1 ω) ∂μ) = clockMean J d := by
  have hb := hW.toIsPreBrownianReal
  have hz := ((hb.hasLaw_eval 1).memLp IsGaussian.memLp_two_id).integrable_sq
  have he : (∫ ω, W 1 ω ^ 2 ∂μ) = 1 := by
    have h := hb.covariance_eval 1 1
    rw [covariance_self (hb.aemeasurable _), variance_eq_integral (hb.aemeasurable _),
      hb.integral_eval] at h
    simpa using h
  have hi (r : ℝ) : Integrable (fun ω => modulus J r (P ω) ^ 2) μ :=
    hp.integrable_comp (modulus_sq_int J r)
  have hm (r : ℝ) : (∫ ω, modulus J r (P ω) ^ 2 ∂μ) =
      ∫ U, modulus J r U ^ 2 ∂wiener :=
    hp.integral_comp (modulus_sq_int J r).aestronglyMeasurable
  have hs : Integrable (fun ω => modulus J d (P ω)^2 + d^2 * modulus J J (P ω)^2) μ :=
    (hi d).add ((hi J).const_mul (d^2))
  refine ⟨(hs.add (hz.const_mul (d^2))).const_mul 3, ?_⟩
  unfold clockBudget clockMean
  rw [integral_const_mul, integral_add hs (hz.const_mul _),
    integral_add (hi d) ((hi J).const_mul _), integral_const_mul, integral_const_mul,
    hm d, hm J, he, mul_one]

end OracleCount.Penalised.Local
