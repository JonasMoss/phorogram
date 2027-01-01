import Survey.Basic
import OneFormula.Basic
import LossWeight.Main

/-! # One formula for the loss, and a loss with a weight

Two statements of section 1 of oracle/survey.md. A *natural length* at x is (f/(n f'²))^(1/3). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {f s ψ v : ℝ → ℝ} {c : ℝ → ℝ → ℝ → ℝ}

/-- θ = (a²/b)^(1/3). Where a density has the slope a and the value b, there are θ n^(1/3) natural lengths
per unit of x. -/
def perUnit (a b : ℝ) : ℝ := (a^2 / b)^(1/3:ℝ)

/-- **One formula.** Let c(a, b, s) be a cost per unit of x, where the slope is a, the density is b, and there is
s of some resource per unit of x. Suppose that a natural length with r of the resource costs b ψ(r), whatever a and
b are. Then the whole cost is the integral of θ f ψ(r) where f' ≠ 0, with r = s/θ, plus the cost of the places
where f' = 0. This is a change of units, and no limit theorem. -/
theorem one_formula (hf : Density f)
    (hc : ∀ a b s, 0 < a → 0 < b → 0 < s → c a b s = perUnit a b * b * ψ (s / perUnit a b))
    (hs : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), 0 < s x)
    (hi : IntegrableOn (fun x => c |deriv f x| (f x) (s x)) (Icc 0 1)) :
    ∫ x in Icc (0:ℝ) 1, c |deriv f x| (f x) (s x) =
      (∫ x in Icc (0:ℝ) 1 ∩ {x | deriv f x ≠ 0},
        perUnit (deriv f x) (f x) * f x * ψ (s x / perUnit (deriv f x) (f x))) +
      ∫ x in Icc (0:ℝ) 1 ∩ {x | deriv f x = 0}, c 0 (f x) (s x) := by
  have hm : MeasurableSet {x | deriv f x = 0} := measurable_deriv f (measurableSet_singleton 0)
  have hm' : MeasurableSet {x | deriv f x ≠ 0} := hm.compl
  rw [unit_eq] at hs
  rw [IntegrableOn, unit_eq] at hi
  have h := OracleCount.OneFormula.one_formula hf.h1 (cost := c) (ψ := ψ) hc hs hi
  have e (x : ℝ) : OracleCount.EdgePlaces.theta f x = perUnit (deriv f x) (f x) := by
    rw [OracleCount.EdgePlaces.theta, perUnit, sq_abs]
  rw [OracleCount.OneFormula.formula, intervalIntegral.integral_of_le (zero_le_one' ℝ),
    intervalIntegral.integral_of_le (zero_le_one' ℝ), ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc] at h
  rw [h]
  congr 1
  · simp only [e]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc inter_subset_left ?_
    intro x hx
    have h0 : deriv f x = 0 := by by_contra h0; exact hx.2 ⟨hx.1, h0⟩
    simp [perUnit, h0]
  · rw [← unit_eq, OracleCount.OneFormula.flat, Measure.restrict_restrict hm, inter_comm]

/-- The least value of ∫ v (H - f)² over all histograms H of the sample X. -/
def weightedOracle {n : ℕ} (v f : ℝ → ℝ) (X : Sample n) : ℝ :=
  ⨅ B : partitions, ∫ x in (0:ℝ)..1, v x * (hist X B x - f x)^2

/-- **A loss with a weight.** Let v be continuous and positive on [0,1]. The least loss is
C n^(-2/3) ∫ v (f|f'|)^(2/3) to first order, in mean and along almost every sequence of observations. The constant
C is that of `oracle_loss`. -/
theorem weighted_loss (hf : Density f) (hv : ContinuousOn v (Icc 0 1)) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < v x) :
    HasRisk f (fun _ => weightedOracle v f) (C * ∫ x in (0:ℝ)..1, v x * (f x * |deriv f x|)^(2/3:ℝ)) ∧
    HasLoss f (fun _ => weightedOracle v f) (C * ∫ x in (0:ℝ)..1, v x * (f x * |deriv f x|)^(2/3:ℝ)) := by
  have e {n : ℕ} (X : Sample n) : weightedOracle v f X = OracleCount.LossWeight.oracleW v f X := by
    simp only [weightedOracle, hist_eq]
    exact iInf_class (fun _ => isPartition_iff) fun B => OracleCount.LossWeight.lossW v f X B
  have h := OracleCount.LossWeight.oracle_weighted hf.h1 hv hpos
  obtain ⟨a, b, hw⟩ := OracleCount.LossWeight.clipW_weight hv hpos
  simp only [HasRisk, HasLoss, samples_eq, sequences_eq, e]
  refine ⟨⟨?_, h.1⟩, h.2⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h1 := (OracleCount.LossWeight.integrable_pricedW hw hf.h1 le_rfl hn).const_mul (n:ℝ)⁻¹
  simp only [OracleCount.LossWeight.pricedW_zero, OracleCount.LossWeight.oracleW_clip,
    inv_mul_cancel_left₀ hn'] at h1
  exact h1.congr (ae_of_all _ fun X => (e X).symm)

end Survey
