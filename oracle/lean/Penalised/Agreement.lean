module
public import Penalised.Direction
public import Penalised.Probe
public import Penalised.Bridge
public import Penalised.Sections
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem agreement_of_bridge (θ p : ℝ)
    (hind : ∀ r : ℝ, 0 < r →
      IndepFun (fun W : Path => W - (W r / r) • probe r) (fun W : Path => W r / r) wiener) :
    Agreement θ p := by
  intro n
  have hd (q : ℚ) : ∀ᵐ W ∂wiener, 0 < q →
      DifferentiableAt ℝ (fun t : ℝ => best θ p n (W + t • probe q)) 0 := by
    by_cases hq : 0 < q
    · have hr : 0 < (q:ℝ) := by exact_mod_cast hq
      exact (slice_ae _ (probe q) (best_measurable θ p n) (fun W => best_convex θ p n W q)
        _ ((ContinuousMap.measurable_eval (q:ℝ)).div_const _) (coord_ac hr)
        (hind q hr)).mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.mpr hd] with W hw
  obtain ⟨k,hk,he⟩ := attained θ p 0 n W
  refine ⟨total (risk W θ) k, fun l hl hl' => risk_eq_of_response hl hk ?_⟩
  exact fun q hq => probe_eq (hw q hq) hl hk hl' he.symm

/-- Simultaneous agreement on every integer horizon. No price sign condition. -/
theorem brownian_agreement (θ p : ℝ) : Agreement θ p :=
  agreement_of_bridge θ p fun _ hr => bridge_independent hr

theorem finite_deriv (θ p : ℝ) :
    ∀ᵐ W ∂wiener, ∀ n : ℕ, ∃ c : ℝ,
      HasDerivAt (fun q => value θ p q n W) c 0 ∧
      HasDerivAt (fun q => S θ p n q W) c 0 ∧
      ∀ l, Tiles 0 n l → total (cost W θ p 0) l = value θ p 0 n W →
        total (integratedLoss W θ) l = c := by
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [brownian_agreement θ p n] with W hw
  obtain ⟨c,hc⟩ := hw
  exact ⟨c,value_deriv_of_active θ p n W c hc,S_deriv_of_active θ p n W c hc,
    fun l hl he => (hl.integratedLoss_eq W θ).trans (hc l hl he)⟩

end OracleCount.Penalised.Local
