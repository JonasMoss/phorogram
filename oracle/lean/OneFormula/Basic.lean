import EdgePlaces.Share

/-! # One formula

Let θ = (f'²/f)^(1/3) be the number of natural lengths per unit of x, in units of n^(1/3). A local
problem has a slope a, a density b and a resource s per unit of x, and costs `cost a b s` per unit of
x. It has the curve ψ (`HasCurve`) if a natural length costs b ψ(r) when it gets r of the resource,
whatever a and b are.

`one_formula`: then ∫ cost(|f'|, f, s) = ∫ θ f ψ(s/θ) + ∫_{f'=0} cost(0, f, s).

The second term is the loss where f is flat. There are no natural lengths there. -/

open MeasureTheory Set Filter
noncomputable section
namespace OracleCount.OneFormula
open GeneralPilot SharpRisk GridGeneral ScoreWeight EdgePlaces
variable {f r s ψ : ℝ → ℝ} {cost : ℝ → ℝ → ℝ → ℝ}

/-- ∫ θ f ψ(r) over [0,1], with r(x) of the resource per natural length at x. -/
def formula (f ψ r : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, theta f x * f x * ψ (r x)

/-- The part of [0,1] where f is flat. -/
def flat (f : ℝ → ℝ) : Set ℝ := {x | deriv f x = 0}

/-- With θ = (a²/b)^(1/3), a unit of x costs θ b ψ(s/θ). -/
def HasCurve (cost : ℝ → ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∀ a b s, 0 < a → 0 < b → 0 < s → cost a b s = unitOf a b * b * ψ (s / unitOf a b)

/-- **One formula.** Every local cost with a curve integrates to ∫ θ f ψ, plus the flat part. -/
theorem one_formula (h : H1Density f) (hc : HasCurve cost ψ) (hs : ∀ᵐ x ∂unitVol, 0 < s x)
    (hi : Integrable (fun x => cost |deriv f x| (f x) (s x)) unitVol) :
    ∫ x in (0:ℝ)..1, cost |deriv f x| (f x) (s x) =
      formula f ψ (fun x => s x / theta f x) + ∫ x in flat f, cost 0 (f x) (s x) ∂unitVol := by
  have hm : MeasurableSet (flat f) := measurable_deriv f (measurableSet_singleton 0)
  have h1 : ∫ x in flat f, cost |deriv f x| (f x) (s x) ∂unitVol =
      ∫ x in flat f, cost 0 (f x) (s x) ∂unitVol :=
    setIntegral_congr_fun hm fun x hx => by
      have : deriv f x = 0 := hx
      simp only [this, abs_zero]
  have h2 : ∫ x in (flat f)ᶜ, cost |deriv f x| (f x) (s x) ∂unitVol =
      ∫ x, theta f x * f x * ψ (s x / theta f x) ∂unitVol := by
    rw [← integral_indicator hm.compl]
    refine integral_congr_ae ?_
    filter_upwards [hs, h1_ae h] with x h3 h4
    by_cases h5 : deriv f x = 0
    · rw [indicator_of_notMem (by simpa [flat] using h5)]
      simp [theta, h5]
    · rw [indicator_of_mem (by simpa [flat] using h5)]
      have h6 : 0 < f x := h4.1.lt_of_ne' fun h6 => h5 (abs_eq_zero.1 (h4.2 h6))
      exact hc _ _ _ (abs_pos.2 h5) h6 h3
  rw [intervalIntegral.integral_of_le zero_le_one, formula,
    intervalIntegral.integral_of_le zero_le_one]
  change ∫ x, _ ∂unitVol = ∫ x, _ ∂unitVol + _
  rw [← integral_add_compl hm hi, h1, h2, add_comm]

/-- If a flat density costs nothing, the formula is all there is. -/
theorem one_formula_free (h : H1Density f) (hc : HasCurve cost ψ) (hs : ∀ᵐ x ∂unitVol, 0 < s x)
    (h0 : ∀ b s, 0 ≤ b → 0 < s → cost 0 b s = 0)
    (hi : Integrable (fun x => cost |deriv f x| (f x) (s x)) unitVol) :
    ∫ x in (0:ℝ)..1, cost |deriv f x| (f x) (s x) = formula f ψ (fun x => s x / theta f x) := by
  rw [one_formula h hc hs hi, integral_eq_zero_of_ae, add_zero]
  refine ae_restrict_of_ae ?_
  filter_upwards [hs, h1_ae h] with x h1 h2 using h0 _ _ h2.1 h1

/-- A curve that is one number K gives K ∫ (f|f'|)^(2/3). -/
theorem formula_const (h : H1Density f) (K : ℝ) (r : ℝ → ℝ) :
    formula f (fun _ => K) r = K * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  rw [formula, intervalIntegral.integral_mul_const, mul_comm]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact integral_congr_ae (theta_mul h)

end OracleCount.OneFormula
