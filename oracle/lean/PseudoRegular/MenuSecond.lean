module

public import PseudoRegular.MenuDivergence
public import PseudoRegular.MenuAlgebra
public import PseudoRegular.MenuProducts
public import PseudoRegular.MenuPair
public import PseudoRegular.MenuLp
public import PseudoRegular.MenuWeightDeriv
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real SharpRisk Finset
local notation "Ω" => ((ℕ → ℝ) × (ℕ → ℝ))
local notation "P" => (gaussLaw.prod gaussLaw)
variable {n m : ℕ}

theorem grid_second_zero {w q : Fin n → ℕ} (hs : StrictMono q)
    (hq : ∀ i, 0 < q i ∧ 0 < w i ∧ q i*w i = m)
    (D β θ : ℝ) (ht : 0 ≤ β*cos θ) :
    let p := angleWeights w q D β θ
    let x := fun ω i => gridLin (gridMat m (w i) (q i)) ω
    ∃ f, MenuZero f ∧ ∀ ω, gridB (p ω) (x ω) - (∑ i, p ω i*∑ j, p ω j*menuTrace q i j) -
      8*(β*cos θ)*gridR (p ω) (x ω) ≤ f ω := by
  by_cases hn : 0 < n
  · let p := angleWeights w q D β θ
    let A := fun i => gridMat m (w i) (q i)
    let x := fun ω i => gridLin (A i) ω
    let y := fun ω i j => gridLin (gridProd (A i) (A j)) ω
    let z := fun i j ω a => x ω i a + x ω j a - 2 * gridMean (p ω) (x ω) a
    let f := fun i j ω => (p ω i * p ω j) * ((∑ a, x ω i a*x ω j a) - menuTrace q i j +
      2*(β*cos θ)*∑ a, z i j ω a * y ω i j a)
    have hp (i) : MenuBounded (fun ω => p ω i) := angle_bounded w q D β θ i
    have hx (i a) : MemLp (fun ω => x ω i a) 2 P := gridLin_lp _ _
    have hz (i j a) : MemLp (fun ω => z i j ω a) 2 P :=
      ((hx i a).add (hx j a)).sub ((gridMean_lp hp hx a).const_mul 2)
    have hf (i j) : MenuZero (f i j) := by
      have hd (ω : Ω) (a : Fin m) : HasDerivAt
          (fun s => p (Function.update ω.1 a.val s,ω.2) i * p (Function.update ω.1 a.val s,ω.2) j)
          (-2*(β*cos θ)*(p ω i*p ω j)*z i j ω a) (ω.1 a) := by
        have hh := (angleWeights_deriv hq D β θ ω i a).mul (angleWeights_deriv hq D β θ ω j a)
        simp only [Function.update_eq_self,Prod.mk.eta] at hh
        convert hh using 1
        unfold z p x A
        ring
      have hh := grid_divergence (gridProd (A i) (A j)) (β*cos θ)
        ((hp i).mul (hp j)) (z i j) (hz i j) hd
      have he : ∑ a, gridProd (A i) (A j) a a = menuTrace q i j := grid_pair_trace hs hq i j
      have he' (ω : Ω) : (∑ a : Fin m, ω.1 a * gridLin (gridProd (A i) (A j)) ω a) =
          ∑ a, x ω i a * x ω j a := grid_prod_dot _ _
      simp_rw [he,he'] at hh
      exact hh
    refine ⟨_, menuZero_sum fun i => menuZero_sum (hf i), ?_⟩
    intro ω
    exact grid_second_sum (p ω) (x ω) (y ω) _ (menuTrace q)
      (fun i => (menuWeight_pos _ _ i).le) (menuWeight_sum hn _ _) ht
      (fun i j => grid_prod_contract (hq i).2.1 (hq i).2.2 (A j) ω)
  have he : n = 0 := by omega
  subst n
  refine ⟨fun _ => 0, ⟨integrable_const _,by simp⟩, ?_⟩
  simp [gridB,gridR,gridMean]

end OracleCount.PseudoRegular
