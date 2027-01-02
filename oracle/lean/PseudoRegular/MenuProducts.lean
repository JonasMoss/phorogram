module

public import PseudoRegular.MenuLinear
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open Finset
local notation "Ω" => ((ℕ → ℝ) × (ℕ → ℝ))
variable {m w q : ℕ}

private theorem lin_comp (A B : Fin m → Fin m → ℝ) (ω : Ω) (a : Fin m) :
    gridLin (gridProd A B) ω a = ∑ b, A a b * gridLin B ω b := by
  simp only [gridLin,gridProd,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem grid_prod_dot (B : Fin m → Fin m → ℝ) (ω : Ω) :
    (∑ a : Fin m, ω.1 a * gridLin (gridProd (gridMat m w q) B) ω a) =
      ∑ a, gridLin (gridMat m w q) ω a * gridLin B ω a := by
  simp_rw [lin_comp,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  unfold gridLin
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [gridMat_symm b a]
  ring

theorem grid_sq_dot (hw : 0 < w) (hm : q*w=m) (ω : Ω) :
    (∑ a : Fin m, ω.1 a * gridLin (gridMat m w q) ω a) =
      ∑ a, (gridLin (gridMat m w q) ω a)^2 := by
  have he : gridProd (gridMat m w q) (gridMat m w q) = gridMat m w q :=
    funext fun a => funext fun b => gridMat_idem hw hm a b
  simpa only [he,sq] using grid_prod_dot (w := w) (q := q) (gridMat m w q) ω

theorem grid_prod_contract (hw : 0 < w) (hm : q*w=m) (B : Fin m → Fin m → ℝ) (ω : Ω) :
    (∑ a, (gridLin (gridProd (gridMat m w q) B) ω a)^2) ≤ ∑ a, (gridLin B ω a)^2 := by
  let v : Ω := (fun k => if h : k < m then gridLin B ω ⟨k,h⟩ else 0,ω.2)
  have hv (a : Fin m) : v.1 a = gridLin B ω a := by simp [v,a.isLt]
  have he (a : Fin m) :
      gridLin (gridProd (gridMat m w q) B) ω a = gridLin (gridMat m w q) v a := by
    rw [lin_comp]
    unfold gridLin
    simp_rw [hv]
    rfl
  have hh := grid_sq_dot hw hm v
  simp_rw [hv] at hh
  have hs : 0 ≤ ∑ a, (gridLin B ω a - gridLin (gridMat m w q) v a)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, hh] at hs
  simp_rw [he]
  linarith

end OracleCount.PseudoRegular
