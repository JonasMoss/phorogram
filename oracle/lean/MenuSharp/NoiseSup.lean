module

public import MenuSharp.Noise
public import SharpCount.Osc
import Mathlib.Tactic

/-! # The largest noise in a cell

`noise_sup`: the fourth power of the noise in one coarse cell is at most a variable D whose mean is
bounded for all numbers of fine steps in a cell. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite SharpCount.Mesh

theorem noise_sup : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h → ∀ c : ℕ, ∃ D : (ℕ → ℝ) → ℝ,
    Measurable D ∧ Integrable D gaussLaw ∧ ∫ f, D f ∂gaussLaw ≤ C ∧ (∀ f, 0 ≤ D f) ∧
      ∀ f, ∀ i < h, (MenuSharp.noise h f (h*c+i))^4 ≤ D f := by
  have h4 := fourth_nonneg
  refine ⟨16*(680*fourth)+1, by positivity, fun h hh c => ?_⟩
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  let J := Nat.log 2 h + 1
  have hJ1 : h ≤ 2^J := (Nat.lt_pow_succ_log_self (by norm_num) h).le
  have hJ2 : 2^J ≤ 2*h := by
    rw [show J = Nat.log 2 h + 1 from rfl, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hh.ne')
  have hinj : Function.Injective fun l : ℕ => h*c+l := add_right_injective _
  obtain ⟨m1, m2⟩ := dya_moment J
  obtain ⟨m3, m4⟩ := comp_moment hinj (dya_measurable J) m1
  refine ⟨fun f => 16/(h:ℝ)^2 * dya J fun l => f (h*c+l), ?_, m3.const_mul _, ?_, fun f => ?_,
    fun f i hi => ?_⟩
  · exact ((dya_measurable J).comp (measurable_pi_iff.2 fun l => measurable_pi_apply _)).const_mul _
  · rw [integral_const_mul, m4]
    have h5 : (4:ℝ)^J ≤ 4*(h:ℝ)^2 := by
      have h6 : ((2:ℝ)^J)^2 ≤ (2*h)^2 := by
        have : ((2:ℝ)^J) ≤ 2*h := by exact_mod_cast hJ2
        gcongr
      calc (4:ℝ)^J = ((2:ℝ)^J)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (2*h)^2 := h6
        _ = _ := by ring
    calc 16/(h:ℝ)^2 * ∫ g, dya J g ∂gaussLaw ≤ 16/(h:ℝ)^2 * (170*fourth*(4*(h:ℝ)^2)) := by
          gcongr; exact m2.trans (by gcongr)
      _ = 16*(680*fourth) := by field_simp; ring
      _ ≤ _ := by linarith
  · have := dya_nonneg J fun l => f (h*c+l); positivity
  · have b1 := dya_bound J (fun l => f (h*c+l)) (hi.le.trans hJ1)
    have b2 := dya_bound J (fun l => f (h*c+l)) hJ1
    have e1 : setSum (blk h c) f = ∑ l ∈ Finset.range h, f (h*c+l) := by
      have h7 := groupSum_eq h f c
      have hs : (√(h:ℝ))⁻¹ ≠ 0 := by positivity
      rw [Finset.sum_range (fun l => f (h*c+l))]
      exact (mul_left_cancel₀ hs h7).symm
    rw [noise_eq hh f c hi, e1]
    set a := ∑ l ∈ Finset.range i, f (h*c+l)
    set b := ∑ l ∈ Finset.range h, f (h*c+l)
    set M := dya J fun l => f (h*c+l)
    have hθ : 0 ≤ (i:ℝ)/h ∧ (i:ℝ)/h ≤ 1 :=
      ⟨by positivity, by rw [div_le_one hh0]; exact_mod_cast hi.le⟩
    have b3 : (a - i/h*b)^4 ≤ 16*M := by
      have h8 : (a - i/h*b)^4 ≤ 8*(a^4 + (i/h*b)^4) := by
        generalize (i:ℝ)/h*b = x
        have k1 : (a-x)^2 ≤ 2*(a^2+x^2) := by nlinarith [sq_nonneg (a+x)]
        have k2 : ((a-x)^2)^2 ≤ (2*(a^2+x^2))^2 := by gcongr
        nlinarith [sq_nonneg (a^2-x^2)]
      have h9 : (i/h*b)^4 ≤ b^4 := by
        rw [mul_pow]
        have : ((i:ℝ)/h)^4 ≤ 1 := pow_le_one₀ hθ.1 hθ.2
        nlinarith [show 0 ≤ b^4 by positivity]
      linarith
    have e2 : ((√(h:ℝ))⁻¹)^4 = 1/(h:ℝ)^2 := by
      rw [inv_pow, show (√(h:ℝ))^4 = ((√(h:ℝ))^2)^2 by ring, Real.sq_sqrt hh0.le, one_div]
    rw [mul_pow, e2]
    calc 1/(h:ℝ)^2*(a - i/h*b)^4 ≤ 1/(h:ℝ)^2*(16*M) := by gcongr
      _ = _ := by ring

end OracleCount.MenuSharp
