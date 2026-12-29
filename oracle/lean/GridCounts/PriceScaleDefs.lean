module
public import GridCounts.PricePsi
import Mathlib.Tactic

/-! # Mesh and price in the unit-slope model

For oracle/notes/ratio-one-general.md §3, (3.2), and §5, Theorem 2.
Writing v = f(x), the change of coordinates multiplies lengths by
(σ²/v)^(1/3). Divide the cost and the price per bin by v.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def priceMesh (Λ v σ : ℝ) := (σ^2/v)^((1:ℝ)/3)/Λ

def priceTilt (v σ β : ℝ) := β * v^(-(3:ℝ)/5) * |σ|^(-(4:ℝ)/5)

variable {Λ v σ : ℝ}

theorem priceMesh_pos (hΛ : 0 < Λ) (hv : 0 < v) (hσ : σ ≠ 0) :
    0 < priceMesh Λ v σ := by
  unfold priceMesh
  positivity

theorem priceMesh_cube (_hΛ : 0 < Λ) (hv : 0 < v) (_hσ : σ ≠ 0) :
    priceMesh Λ v σ ^ 3 = (σ^2/v)/Λ^3 := by
  rw [priceMesh,div_pow,← rpow_mul_natCast (by positivity)]
  norm_num

theorem priceTilt_scale (hΛ : 0 < Λ) (hv : 0 < v) (hσ : σ ≠ 0) (β : ℝ) :
    β * Λ^(-(6:ℝ)/5) = v * linePrice (priceMesh Λ v σ) (priceTilt v σ β) := by
  have hs := abs_pos.mpr hσ
  have hm : (priceMesh Λ v σ ^ 3)^((2:ℝ)/5) =
      |σ|^((4:ℝ)/5) / v^((2:ℝ)/5) / Λ^((6:ℝ)/5) := by
    rw [priceMesh_cube hΛ hv hσ,div_rpow (by positivity) (by positivity),
      div_rpow (by positivity) hv.le,← sq_abs σ,
      ← rpow_natCast_mul hs.le,← rpow_natCast_mul hΛ.le]
    norm_num
  have hs' : |σ|^(-(4:ℝ)/5) * |σ|^((4:ℝ)/5) = 1 := by
    rw [← rpow_add hs]
    norm_num
  have hv' : v * (v^(-(3:ℝ)/5) / v^((2:ℝ)/5)) = 1 := by
    rw [← rpow_sub hv,show -(3:ℝ)/5-2/5 = -1 by norm_num,rpow_neg_one,mul_inv_cancel₀ hv.ne']
  rw [linePrice,priceTilt,hm,neg_div,rpow_neg hΛ.le]
  calc
    _ = β * (v * (v^(-(3:ℝ)/5) / v^((2:ℝ)/5))) *
          (|σ|^(-(4:ℝ)/5) * |σ|^((4:ℝ)/5)) / Λ^((6:ℝ)/5) := by
      rw [hs',hv']
      ring
    _ = _ := by ring

end OracleCount.GridCone
