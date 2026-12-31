module
public import GridCounts.ConeSampleExample
import Mathlib.Tactic

/-! # Choosing the clipping level and the pair tolerance

For oracle/notes/ratio-one-general.md, §5, Step 4.
Fix the clipping level before the pair tolerance. Neither depends on
sample size. The grid error vanishes when Λ is little-o of the cube root.
-/

open Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem lln_parameters {B c A R : ℝ} {Λ : ℕ → ℝ}
    (hB : 0 < B) (hc : 0 < c) (hA : 0 < A) (_hR : 0 < R)
    (hΛ : Tendsto (fun n => Λ n / cubeTime n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ η ε : ℝ, 0 < ζ → 0 < η → 0 < ε →
      ∃ K : ℝ, 0 < K ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in atTop, ∀ d : ℝ, 0 < d → d ≤ ζ →
        ((4*B + K^2*((A+8)/cubeTime n))*((2*ζ+d)/c) + 2*K^2*e)/(η/2)^2 +
          (2*B/K + 2*(2*R*Λ n)*((A+8)/cubeTime n))/(η/2) ≤ C*ζ/η^2 + ε := by
  refine ⟨48*B/c,by positivity,?_⟩
  intro ζ η ε _hζ hη hε
  let K := 16*B/(ε*η)
  have hK : 0 < K := by unfold K; positivity
  let e := ε*η^2/(32*K^2)
  refine ⟨K,hK,e,by unfold e; positivity,?_⟩
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have htail : Tendsto (fun n => 2*(2*R*Λ n)*((A+8)/cubeTime n)) atTop (𝓝 0) := by
    convert hΛ.const_mul (4*R*(A+8)) using 1
    · ext n
      ring
    · simp
  have hfirst := (((((ht.const_div_atTop (A+8)).const_mul (K^2)).const_add
    (4*B)).mul_const ((2*ζ+ζ)/c)).add_const (2*K^2*e)).div_const ((η/2)^2)
  have hsecond := (htail.const_add (2*B/K)).div_const (η/2)
  have hlim := hfirst.add hsecond
  have hstrict : ((4*B + K^2*0)*((2*ζ+ζ)/c) + 2*K^2*e)/(η/2)^2 +
      (2*B/K + 0)/(η/2) < 48*B/c*ζ/η^2 + ε := by
    have h₁ : (2*K^2*e)/(η/2)^2 = ε/4 := by unfold e; field_simp; ring
    have h₂ : (2*B/K)/(η/2) = ε/4 := by unfold K; field_simp; ring
    have h₃ : 4*B*((2*ζ+ζ)/c)/(η/2)^2 = 48*B/c*ζ/η^2 := by ring
    rw [mul_zero, add_zero, add_zero, add_div, h₁, h₂, h₃]
    linarith
  filter_upwards [hlim.eventually (gt_mem_nhds hstrict),ht.eventually_gt_atTop 0] with n hn ht'
  intro d _hd hd
  refine le_trans ?_ hn.le
  exact add_le_add_left (div_le_div_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add_right hd _) hc.le)
      (by positivity)) _) (sq_nonneg _)) _

end OracleCount.GridCone
