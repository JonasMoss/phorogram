module

public import PseudoRegular.MenuMoments
public import PseudoRegular.MenuWeightDeriv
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


theorem grid_divergence (A : Fin m → Fin m → ℝ) (t : ℝ) {r : Ω → ℝ}
    (hr : MenuBounded r) (z : Ω → Fin m → ℝ)
    (hz : ∀ a, MemLp (fun ω => z ω a) 2 P)
    (hd : ∀ ω : Ω, ∀ a : Fin m, HasDerivAt (fun s => r (Function.update ω.1 a.val s,ω.2))
      (-2*t*r ω*z ω a) (ω.1 a)) :
    MenuZero (fun ω => r ω * ((∑ a : Fin m, ω.1 a * gridLin A ω a) - (∑ a, A a a) +
      2*t*∑ a, z ω a * gridLin A ω a)) := by
  let f := fun a ω => r ω * gridLin A ω a
  let d := fun (a : Fin m) ω => -2*t*r ω*z ω a * gridLin A ω a + r ω*A a a
  have h (a : Fin m) : MenuZero (fun ω => ω.1 a * f a ω - d a ω) := by
    have hf : MemLp (f a) 2 P := hr.lp (gridLin_lp A a)
    have hi : Integrable (fun ω => ω.1 a * f a ω) P := (grid_coord_lp a).integrable_mul hf
    have hj : Integrable (d a) P := by
      have hh : MemLp (fun ω => -2*t*r ω*z ω a) 2 P := by
        simp_rw [mul_assoc (-2*t)]
        exact (hr.lp (hz a)).const_mul _
      exact (hh.integrable_mul (gridLin_lp A a)).add (hr.int (integrable_const _))
    refine ⟨hi.sub hj,?_⟩
    rw [integral_sub hi hj, sub_eq_zero]
    refine menu_stein_fst a ?_ (hf.integrable (by norm_num)) hi hj
    intro ω
    have he := (hd ω a).mul (gridLin_deriv A a a ω)
    simp only [Function.update_eq_self] at he
    exact he
  convert menuZero_sum h using 1
  ext ω
  unfold f d
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ring

end OracleCount.PseudoRegular
