module

public import PseudoRegular.MenuLinear
public import PseudoRegular.MenuCoordinate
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
variable {n m : ℕ}


def MenuBounded (p : Ω → ℝ) : Prop := Measurable p ∧ ∀ ω, ‖p ω‖ ≤ 1

theorem MenuBounded.mul {p q : Ω → ℝ} (hp : MenuBounded p) (hq : MenuBounded q) :
    MenuBounded (fun ω => p ω * q ω) := by
  refine ⟨hp.1.mul hq.1,fun ω => ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hp.2 ω)).trans (hq.2 ω)

theorem MenuBounded.lp {p f : Ω → ℝ} (hp : MenuBounded p) (hf : MemLp f 2 P) :
    MemLp (fun ω => p ω * f ω) 2 P := by
  refine hf.of_le (hp.1.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hp.2 ω)

theorem MenuBounded.int {p f : Ω → ℝ} (hp : MenuBounded p) (hf : Integrable f P) :
    Integrable (fun ω => p ω * f ω) P :=
  hf.bdd_mul hp.1.aestronglyMeasurable (ae_of_all _ hp.2)

def MenuZero (f : Ω → ℝ) := Integrable f P ∧ (∫ ω, f ω ∂P) = 0

theorem menuZero_sum {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ}
    (h : ∀ i, MenuZero (f i)) : MenuZero (fun ω => ∑ i, f i ω) := by
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1,?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact sum_eq_zero fun i _ => (h i).2

end OracleCount.PseudoRegular
