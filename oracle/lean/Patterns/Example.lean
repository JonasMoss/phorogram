module
public import Patterns.Empirical
import Mathlib.Tactic

/-! # Pieces 1/2, 1/3 and 1/6

These are not powers of one number, so one constant serves all densities. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Patterns
open HaarRisk SharpRisk GeneralPilot Information

def halfThirdSixth : Pattern where
  k := 3
  p := ![1/2,1/3,1/6]
  two := by norm_num
  pos j := by fin_cases j <;> norm_num
  sum := by norm_num [Fin.sum_univ_three]

theorem half_third_sixth : ∃ L : ℝ, sharpC < L ∧ ∀ f, H1Density f →
    Tendsto (patternRisk (fun _ : Unit => halfThirdSixth) f) atTop (𝓝 (L * J f)) := by
  refine (pattern_limit fun _ : Unit => halfThirdSixth).resolve_left ?_
  rintro ⟨r,_,h⟩
  obtain ⟨a,ha⟩ := h () (0 : Fin 3)
  obtain ⟨b,hb⟩ := h () (1 : Fin 3)
  change (1/2:ℝ) = r^a at ha
  change (1/3:ℝ) = r^b at hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb
  have h1 : (1/2:ℝ)^b = (1/3)^a := by rw [ha,hb,← pow_mul,← pow_mul,mul_comm]
  have h2 : 2^b = 3^a := by
    rw [one_div,one_div,inv_pow,inv_pow,inv_inj] at h1
    exact_mod_cast h1
  have h3 : Even (3^a) := h2 ▸ (Nat.even_pow.mpr ⟨even_two,hb0⟩)
  exact absurd (Nat.even_pow.mp h3).1 (by decide)

end OracleCount.Patterns
