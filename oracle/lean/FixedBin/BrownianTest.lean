module

public import FixedBin.Maximizer
public import FixedBin.Tangent
public import FixedBin.Envelope
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Brownian limit tests for oracle/note/fixed-bin/README.md, “Different orders
at the winning cut”. Use countably many rational near maximizers to test the
global maximizer and to prove its almost everywhere measurability. -/

open MeasureTheory Filter Topology BoundedContinuousFunction
noncomputable section
@[expose] public section
namespace OracleCount.FixedBin
open HistogramAIC.Linear

def objective (s : ℝ) (Y : ℝ → ℝ) (u : ℝ) := slope s * Y u - drift s * u ^ order s

def location (s : ℝ) := maximizer (slope s) (drift s) (order s)

def upperTest (s : ℝ) (g : ℝ × ℝ × ℝ →ᵇ ℝ) (R δ : ℝ) (Y : ℝ → ℝ) :=
  envelope (fun u => g (tangent s u)) ‖g‖ R δ (objective s Y)

theorem measurable_objective (s : ℝ) : Measurable (objective s) :=
  measurable_pi_iff.mpr fun u => by
    unfold objective
    fun_prop

theorem measurable_upperTest (s : ℝ) (g : ℝ × ℝ × ℝ →ᵇ ℝ) (R δ : ℝ) :
    Measurable (upperTest s g R δ) :=
  (measurable_envelope _ _ _ _).comp (measurable_objective s)

theorem upperTest_bound (s : ℝ) (g : ℝ × ℝ × ℝ →ᵇ ℝ) (R δ : ℝ) (Y : ℝ → ℝ) :
    |upperTest s g R δ Y| ≤ ‖g‖ :=
  envelope_bound (g := fun u => g (tangent s u))
    (fun u => g.norm_coe_le_norm (tangent s u)) R δ (objective s Y)

private theorem test_ae {s : ℝ} (hs : s = first ∨ s = second)
    {g : ℝ → ℝ} {B : ℝ} (hg : ∀ u, |g u| ≤ B) (hc : Continuous g) :
    ∀ᵐ p ∂law, Tendsto (fun k : ℕ => envelope g B k (1/((k:ℝ)+1)) (objective s (W p)))
      atTop (𝓝 (g (location s p))) := by
  have ha : slope s ≠ 0 := by linarith [(slope_bounds (center_mem hs)).2]
  have hm : order s = 2 ∨ order s = 4 := by unfold order; split <;> simp
  filter_upwards [ae_maximizer ha (drift_pos hs) hm, ae_coercive ha (drift_pos hs) hm]
    with p hp ht
  have hz : Continuous (objective s (W p)) :=
    (continuous_const.mul (W_cont p)).sub (continuous_const.mul (continuous_id.pow _))
  exact tendsto_envelope hg hc hz hp ht

/-- The envelopes for arctan stay bounded. Taking tan of their limit recovers
the real maximizer outside one null set. -/
theorem aemeasurable_location {s : ℝ} (hs : s = first ∨ s = second) :
    AEMeasurable (location s) law := by
  have ha : ∀ u, |Real.arctan u| ≤ Real.pi/2 :=
    fun u => abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan u).le, (Real.arctan_lt_pi_div_two u).le⟩
  have h : AEMeasurable (Real.arctan ∘ location s) law :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun (k : ℕ) p =>
        envelope Real.arctan (Real.pi/2) k (1/((k:ℝ)+1)) (objective s (W p)))
      (fun k => ((measurable_envelope _ _ _ _).comp
        ((measurable_objective s).comp (measurable_pi_iff.mpr W_meas))).aemeasurable)
      (test_ae hs ha Real.continuous_arctan)
  have ht : Measurable Real.tan := by
    simp_rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  exact (ht.comp_aemeasurable h).congr (ae_of_all _ fun p => Real.tan_arctan _)

theorem upperTest_limit {s : ℝ} (hs : s = first ∨ s = second) (g : ℝ × ℝ × ℝ →ᵇ ℝ) :
    Tendsto (fun k : ℕ => ∫ p, upperTest s g k (1/((k:ℝ)+1)) (W p) ∂law) atTop
      (𝓝 (∫ p, g (tangent s (location s p)) ∂law)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun k => ((measurable_upperTest _ _ _ _).comp
      (measurable_pi_iff.mpr W_meas)).aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ fun p => upperTest_bound _ _ _ _ _) ?_
  exact test_ae hs (g := fun u => g (tangent s u))
    (fun u => g.norm_coe_le_norm (tangent s u)) (g.continuous.comp (continuous_tangent s))

end OracleCount.FixedBin
