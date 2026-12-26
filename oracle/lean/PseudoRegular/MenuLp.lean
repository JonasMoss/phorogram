module

public import PseudoRegular.MenuMoments
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk Finset
local notation "Ω" => ((ℕ → ℝ) × (ℕ → ℝ))
local notation "P" => (gaussLaw.prod gaussLaw)

theorem angle_bounded (w q : Fin n → ℕ) (D β θ : ℝ) (i : Fin n) :
    MenuBounded (fun ω => angleWeights w q D β θ ω i) := by
  constructor
  · unfold angleWeights menuWeight menuAngle gridGains normalGains countGain
    fun_prop
  intro ω
  unfold angleWeights
  rw [Real.norm_eq_abs,abs_of_pos (menuWeight_pos _ _ _)]
  exact menuWeight_le_one _ _ _

variable {p : Ω → Fin n → ℝ} (hp : ∀ i, MenuBounded (fun ω => p ω i))
variable {x : Ω → Fin n → Fin m → ℝ} (hx : ∀ i a, MemLp (fun ω => x ω i a) 2 P)

include hp hx in
theorem gridMean_lp (a : Fin m) : MemLp (fun ω => gridMean (p ω) (x ω) a) 2 P :=
  memLp_finsetSum _ fun i _ => (hp i).lp (hx i a)

include hp hx in
theorem gridR_int : Integrable (fun ω => gridR (p ω) (x ω)) P :=
  integrable_finsetSum _ fun i _ => (hp i).int (integrable_finsetSum _ fun a _ =>
    (memLp_two_iff_integrable_sq (hx i a).aestronglyMeasurable).mp (hx i a))

include hp hx in
theorem gridB_int : Integrable (fun ω => gridB (p ω) (x ω)) P :=
  integrable_finsetSum _ fun a _ =>
    (memLp_two_iff_integrable_sq (gridMean_lp hp hx a).aestronglyMeasurable).mp (gridMean_lp hp hx a)

include hp in
theorem gridA_int (q : Fin n → ℝ) :
    Integrable (fun ω => ∑ i, p ω i*q i) P :=
  integrable_finsetSum _ fun i _ => (hp i).int (integrable_const _)

include hp in
theorem gridT_int (T : Fin n → Fin n → ℝ) :
    Integrable (fun ω => ∑ i, p ω i*∑ j, p ω j*T i j) P :=
  integrable_finsetSum _ fun i _ => (hp i).int (gridA_int hp (T i))

end OracleCount.PseudoRegular
