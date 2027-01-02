module
public import Penalised.FastStationaryExterior
public import Penalised.FastSlopeSumPriceExample
import Mathlib.Tactic

/-! A strictly positive density with a genuine interior minimum and observable empirical fits. See oracle/notes/critical-optimum.md, Positive stationary points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryExample
open Real Set MeasureTheory Filter Topology Polynomial StationaryCore AttainedFamily SlopeSumPriceExample
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C : Bins} {e : ℝ × ℝ}
    {a b w h L U l α K M T R γ s D c v m : ℝ}
    {N : ℕ → ℕ} {V W A : ℕ → ℝ}

def bowl (x : ℝ) := 3*x^2 - 3*x + 3/2

def poly : Polynomial ℝ := Polynomial.C 3 * X^2 - Polynomial.C 3 * X + Polynomial.C (3/2)

theorem positive (x : ℝ) : 0 < bowl x := by
  unfold bowl
  nlinarith [sq_nonneg (x-1/2)]

theorem density : H1Density bowl := by
  have hs : ContDiff ℝ 1 bowl := by unfold bowl; fun_prop
  refine ⟨hs.contDiffOn.absolutelyContinuousOnInterval,
    ((hs.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _,
    fun x _ => (positive x).le, ?_⟩
  unfold bowl
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by simp),
      intervalIntegral.integral_sub
        (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  norm_num

/-- A nonempty family of fits at width n^(-1/2). Every fixed price offset and every
radius exponent above 3/5 work for this same family. -/
theorem quadratic (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    let V := gap width
    let W := fun n => (countScale V n)⁻¹
    ∃ E, Family id V W width bowl α E ∧
      ∀ z β : ℝ, 3/5 < β →
        Tendsto (fun n => StationaryMean.mean bowl γ (W n) (usePrice E (prices V z) n)
          (band (1/2) ((V n)^(-β)))) atTop (𝓝 0) := by
  obtain ⟨E,r⟩ := exists_family regime ha bowl
  refine ⟨E,r,?_⟩
  intro z β hβ
  have hrow := (trial r (prices_nn regime.level z)).row (AttainedRisk.price_ratio regime.level z)
  refine StationaryCore.power (k:=1) (P:=poly) (β:=β) hrow density
    (fun x _ => positive x) (fun y _ => by simp [bowl,poly]) hg
    (by norm_num : (1/2:ℝ) ∈ Icc (0:ℝ) 1) ?_ (by norm_num; linarith)
  rw [pow_one,dvd_iff_isRoot,IsRoot.def]
  norm_num [poly,Polynomial.derivative_mul]


/-- The assumptions of the moving-band theorem hold for the quadratic at every
fixed price offset. -/
theorem admissible (ha : 0 ≤ α) (z : ℝ) :
    let V := gap width
    let W := fun n => (countScale V n)⁻¹
    H1Density bowl ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 < bowl x) ∧
    (∀ x ∈ Icc (0:ℝ) 1, bowl x = poly.eval x) ∧ poly.derivative ≠ 0 ∧
    Tendsto (LocateProbe.offset (prices V z) V) atTop atTop ∧
    ∃ E, LocateBudget.Row id V W width (prices V z) bowl α E := by
  obtain ⟨E,r⟩ := exists_family regime ha bowl
  refine ⟨density,fun x _ => positive x,fun x _ => by simp [bowl,poly],?_,?_,_,
    (trial r (prices_nn regime.level z)).row (AttainedRisk.price_ratio regime.level z)⟩
  · intro h
    have he := congrArg (Polynomial.eval 0) h
    norm_num [poly,Polynomial.derivative_mul] at he
  refine tendsto_atTop_mono' atTop ?_ (tendsto_log_atTop.comp regime.level)
  filter_upwards [(tendsto_log_atTop.comp regime.level).eventually (eventually_ge_atTop (-z))]
    with i hi
  simp only [Function.comp_apply] at hi ⊢
  unfold LocateProbe.offset prices EndpointPrice.price LossProbe.center
  linarith

end OracleCount.Penalised.Extreme.Fast.StationaryExample
