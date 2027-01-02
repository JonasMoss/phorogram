module

public import PseudoRegular.MenuProjection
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


def gridLin (A : Fin m → Fin m → ℝ) (ω : Ω) (a : Fin m) :=
  ∑ b, A a b * ω.1 b

def gridProd (A B : Fin m → Fin m → ℝ) (a b : Fin m) :=
  ∑ k, A a k * B k b

def gridMean (p : Fin n → ℝ) (x : Fin n → Fin m → ℝ) (a : Fin m) :=
  ∑ i, p i * x i a

def gridR (p : Fin n → ℝ) (x : Fin n → Fin m → ℝ) :=
  ∑ i, p i * ∑ a, (x i a)^2

def gridB (p : Fin n → ℝ) (x : Fin n → Fin m → ℝ) :=
  ∑ a, (gridMean p x a)^2

theorem grid_coord_lp (a : ℕ) : MemLp (fun ω : Ω => ω.1 a) 2 P := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hi : Integrable (fun g => g a ^ 2) gaussLaw := by
    simpa using gaussLaw_sum_sq_integrable {a}
  exact hi.comp_fst _

theorem gridLin_lp (A : Fin m → Fin m → ℝ) (a : Fin m) :
    MemLp (fun ω => gridLin A ω a) 2 P :=
  memLp_finsetSum _ fun b _ => (grid_coord_lp b).const_mul _

end OracleCount.PseudoRegular
