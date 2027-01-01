import TameRate.Places

/-! # The special places of the pole (1-β) x^(-β)

They are 0, where it is a pole, and 1, where it is mild. So `TameRate.Places` holds without an o-minimal structure. -/

open MeasureTheory Set Filter
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {β : ℝ}

theorem places_pow (h0 : 0 < β) (h1 : β < 1/2) : Places (cut (Shape.pow β)) {0, 1} := by
  have hb : 0 < 1-β := by linarith
  have hS := Infinite.cut_sDens (Shape.pow_dens h1)
  rw [cut_pow] at hS ⊢
  refine ⟨?_, by simp, by simp, fun a b ha hb1 _ => ?_, fun p hp s R hR hl hr => ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  · have hin {x} (hx : x ∈ Ioo a b) : x ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb1⟩
    refine ⟨fun x hx => (Shape.pow_deriv (hin hx)).differentiableAt.differentiableWithinAt,
      Or.inl fun x hx y hy hxy => ?_⟩
    rw [(Shape.pow_deriv (hin hx)).deriv, (Shape.pow_deriv (hin hy)).deriv]
    have h2 : y^(-β-1) ≤ x^(-β-1) := Real.rpow_le_rpow_of_nonpos (hin hx).1 hxy (by linarith)
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    nlinarith
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · cases s
      · simp only [lft, Bool.false_eq_true, ite_false] at hl; linarith
      · have hm {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (hyz : y ≤ z) :
            Shape.pow β z ≤ Shape.pow β y := by
          rw [Shape.pow_eq ⟨hy.1, hy.2.le⟩, Shape.pow_eq ⟨hz.1, hz.2.le⟩]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy.1 hyz (by linarith)) hb.le
        have e (y : ℝ) : pt true 0 y = y := by simp [pt]
        refine ⟨1, one_pos, Or.inr ⟨β, ⟨⟨one_pos, by simp [lft], by simp [rgt], h0, by linarith, Or.inr ?_,
          fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩, fun y hy z hz hyz => ?_⟩⟩⟩
        · intro y hy z hz hyz
          simp only [lft, rgt, ite_true, zero_add] at hy hz
          exact hm hy hz hyz
        · rw [e]; exact (Shape.pow_deriv hy).differentiableAt
        · rw [e, Shape.pow_eq ⟨hy.1, hy.2.le⟩]
          have := hy.1
          positivity
        · have hy0 := hy.1
          have e2 : y*|deriv (Shape.pow β) y| = β*Shape.pow β y := by
            rw [(Shape.pow_deriv hy).deriv, Shape.pow_eq ⟨hy.1, hy.2.le⟩, abs_mul, abs_of_pos hb, abs_mul, abs_neg,
              abs_of_pos h0, abs_of_pos (by positivity), show -β-1 = -β + (-1) by ring, Real.rpow_add hy0,
              Real.rpow_neg_one]
            field_simp
          rw [e, e2]
          exact ⟨le_rfl, mul_le_of_le_one_left (hS.nonneg y) (by linarith)⟩
        · simp only [e]; exact hm hy hz hyz
    · cases s
      · have hin {y : ℝ} (hy : y ∈ Ioo (0:ℝ) (1/2)) : pt false 1 y ∈ Ioo (0:ℝ) 1 ∧ 1/2 ≤ pt false 1 y := by
          simp only [pt, Bool.false_eq_true, ite_false]
          exact ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, by linarith [hy.2]⟩
        have hpow {x c : ℝ} (hx : 1/2 ≤ x) (hc : -2 ≤ c) (hc0 : c ≤ 0) : x^c ≤ 4 := by
          calc x^c ≤ (1/2)^c := Real.rpow_le_rpow_of_nonpos (by norm_num) hx hc0
            _ ≤ (1/2)^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc
            _ = 4 := by rw [Real.rpow_neg (by norm_num)]; norm_num
        refine ⟨1/2, by norm_num, Or.inl ⟨4, by norm_num, mild_of (by norm_num) (fun y hy =>
          (Shape.pow_deriv (hin hy).1).differentiableAt) (by norm_num) fun y hy => ?_⟩⟩
        obtain ⟨a1, a2⟩ := hin hy
        have a3 := a1.1
        rw [(Shape.pow_deriv a1).deriv, Shape.pow_eq ⟨a1.1, a1.2.le⟩]
        have b1 := hpow a2 (show -2 ≤ -β by linarith) (by linarith)
        have b2 := hpow a2 (show -2 ≤ -β-1 by linarith) (by linarith)
        have c1 : 0 < pt false 1 y ^ (-β) := by positivity
        have c2 : 0 < pt false 1 y ^ (-β-1) := by positivity
        refine ⟨by nlinarith, ?_⟩
        rw [abs_mul, abs_of_pos hb, abs_mul, abs_neg, abs_of_pos h0, abs_of_pos c2]
        have d1 : β * pt false 1 y ^ (-β-1) ≤ 1*4 := mul_le_mul (by linarith) b2 c2.le zero_le_one
        have d2 : (1-β)*(β * pt false 1 y ^ (-β-1)) ≤ 1*(1*4) :=
          mul_le_mul (by linarith) d1 (by positivity) zero_le_one
        have d3 : y*((1-β)*(β * pt false 1 y ^ (-β-1))) ≤ 1*(1*(1*4)) :=
          mul_le_mul (by linarith [hy.2]) d2 (by positivity) zero_le_one
        linarith
      · simp only [rgt, ite_true] at hr; linarith

end OracleCount.TameRate
