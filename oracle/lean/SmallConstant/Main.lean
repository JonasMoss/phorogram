module

public import SmallConstant.KinkLower
public import SmallConstant.KinkUpper
public import SmallConstant.Gamma
public import BrownianRange.Main
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Numerical bounds for the constant c

c = `lawC` is the limit of √r (φ(r) - C), where φ(r) is the least cost per unit length with r
equally spaced allowed knots per unit, and C = `sharpC` the least cost with free knots. -/

open Filter
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.SmallConstant
open SharpRisk PhiFinite

/-- The bounds in terms of C and γ = -ζ(1/2)/√(2π). -/
theorem lawC_formula :
    2 * (-(riemannZeta (1/2)).re / √(2 * Real.pi)) * (2/(3*Real.pi) * sharpC^(3/2:ℝ)) ≤ lawC ∧
      lawC ≤ 2 * (-(riemannZeta (1/2)).re / √(2 * Real.pi)) := by
  have h := gamma_between.1
  have h0 : 0 ≤ 2 * (-(riemannZeta (1/2)).re / √(2 * Real.pi)) := by linarith
  rw [lawC_eq_zeta]
  exact ⟨mul_le_mul_of_nonneg_left kinkLim_ge h0, mul_le_of_le_one_right h0 kinkLim_le⟩

/-- **The constant c lies between 0.01005 and 1.1652.** -/
theorem lawC_between : (0.01005:ℝ) < lawC ∧ lawC < (1.1652:ℝ) := by
  obtain ⟨h1, h2⟩ := lawC_formula
  obtain ⟨g1, g2⟩ := gamma_between
  refine ⟨lt_of_lt_of_le ?_ h1, h2.trans_lt g2⟩
  have hC := BrownianRange.sharpC_between.1
  have h0 : 0 < sharpC := lt_trans (by norm_num) hC
  have hp : 0 < sharpC^(3/2:ℝ) := Real.rpow_pos_of_pos h0 _
  have hs : (sharpC^(3/2:ℝ))^2 = sharpC^3 := by
    rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_natCast]; norm_num
  have l3 : (0.11826:ℝ)^3 < sharpC^3 := pow_lt_pow_left₀ hC (by norm_num) (by norm_num)
  rw [← hs] at l3
  have a2 : 0.040668 < sharpC^(3/2:ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 hp.le (lt_trans (by norm_num) l3)
  have b1 : (0.2122:ℝ) < 2/(3*Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]
    have := Real.pi_lt_d6
    norm_num at *; linarith
  calc (0.01005:ℝ) < 1.1647 * (0.2122 * 0.040668) := by norm_num
    _ < _ := by gcongr

/-- The same, written out. -/
example : ∃ c : ℝ, 0.01005 < c ∧ c < 1.1652 ∧
    Tendsto (fun r : ℝ => √r * (GridGeneral.phi r - sharpC)) atTop (𝓝 c) :=
  ⟨lawC, lawC_between.1, lawC_between.2, phi_limit⟩

end OracleCount.SmallConstant
