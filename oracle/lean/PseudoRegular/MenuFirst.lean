module

public import PseudoRegular.MenuDivergence
public import PseudoRegular.MenuAlgebra
public import PseudoRegular.MenuProducts
public import PseudoRegular.MenuLp
import Mathlib.Tactic

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk Real
local notation "Ω" => ((ℕ → ℝ) × (ℕ → ℝ))
local notation "P" => (gaussLaw.prod gaussLaw)
variable {n m : ℕ}

/-- Summing the first Gaussian integration by parts over all candidate grids. -/
theorem grid_first_zero {w q : Fin n → ℕ} (hq : ∀ i, 0 < q i ∧ 0 < w i ∧ q i*w i = m)
    (D β θ : ℝ) :
    let p := angleWeights w q D β θ
    let x := fun ω i => gridLin (gridMat m (w i) (q i)) ω
    MenuZero (fun ω => gridR (p ω) (x ω) - (∑ i, p ω i*(q i:ℝ)) +
      2*(β*cos θ)*(gridR (p ω) (x ω) - gridB (p ω) (x ω))) := by
  let p := angleWeights w q D β θ
  let x := fun ω i => gridLin (gridMat m (w i) (q i)) ω
  have hx (i : Fin n) (a : Fin m) : MemLp (fun ω => x ω i a) 2 P := gridLin_lp _ a
  have hp (i) : MenuBounded (fun ω => p ω i) := angle_bounded w q D β θ i
  have hz (i : Fin n) : MenuZero (fun ω => p ω i *
      ((∑ a, (x ω i a)^2) - (q i:ℝ) +
        2*(β*cos θ)*∑ a, (x ω i a - gridMean (p ω) (x ω) a)*x ω i a)) := by
    have h := grid_divergence (gridMat m (w i) (q i)) (β*cos θ) (hp i)
      (fun ω a => x ω i a - gridMean (p ω) (x ω) a)
      (fun a => (hx i a).sub (gridMean_lp hp hx a))
      (fun ω a => angleWeights_deriv hq D β θ ω i a)
    simp_rw [grid_sq_dot (hq i).2.1 (hq i).2.2, gridMat_diag (hq i).2.1 (hq i).2.2] at h
    exact h
  convert menuZero_sum hz using 1
  funext ω
  exact (grid_first_sum (p ω) (x ω) (β*cos θ) (fun i => (q i:ℝ))).symm

end OracleCount.PseudoRegular
