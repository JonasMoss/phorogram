module
public import Penalised.FastPressureTuple
import Mathlib.Tactic

/-! Explicit inverse square root spacings for the four prices p−1,p,p+1,p+2. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureWindow
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope
open scoped Classical

variable {p q : ℝ}

theorem anti (hp : 0 < p) (hq : p < q) : pos q < pos p :=
  one_div_lt_one_div_of_lt (by positivity) (sqrt_lt_sqrt hp.le hq)

theorem sq (hp : 0 < p) : p * pos p ^ 2 = 1 := by
  unfold pos
  rw [div_pow,sq_sqrt hp.le]
  field_simp

theorem diff (hp : 0 < p) (hq : 0 < q) :
    pos p ^ 2 - pos q ^ 2 = (q-p) * (pos p)^2 * (pos q)^2 := by
  linear_combination pos p ^ 2 * -(sq hq) + pos q ^ 2 * (sq hp)

theorem lower_step (hp : 0 < p) : pos (p+1)^3 ≤ 2*(pos p - pos (p+1)) := by
  have hm := anti hp (lt_add_one p)
  have h₁ : 0 < pos p := by unfold pos; positivity
  have h₂ : 0 < pos (p+1) := by unfold pos; positivity
  have hd := diff hp (show 0 < p+1 by positivity)
  rw [add_sub_cancel_left,one_mul] at hd
  apply le_of_mul_le_mul_left _ h₁
  linarith only [hd,mul_le_mul_of_nonneg_right hm.le
    (show 0 ≤ pos p * pos (p+1)^2 by positivity),sq_nonneg (pos p - pos (p+1))]

theorem window (hp : 4 ≤ p) :
    let a := pos (p+2)
    let b := pos (p+1)
    let c := pos p
    let d := pos (p-1)
    0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d ≤ 1 ∧
    c ≤ 2*a ∧ d-a ≤ 6*c^3 ∧ c^3 ≤ 16*(b-a) ∧ c^3 ≤ 16*(d-c) := by
  have h : 0 < p := by linarith
  have ha : 0 < pos (p+2) := by unfold pos; positivity
  have hc : 0 < pos p := by unfold pos; positivity
  have hd : 0 < p-1 := by linarith
  have hab := anti (show 0 < p+1 by positivity) (show p+1 < p+2 by linarith)
  have hbc := anti h (lt_add_one p)
  have hcd := anti hd (show p-1 < p by linarith)
  have hu : pos (p-1) ≤ 1 := by
    unfold pos
    exact (one_div_le_one_div_of_le zero_lt_one (one_le_sqrt.mpr (by linarith : 1 ≤ p-1))).trans
      (by norm_num)
  have h₁ : pos p ≤ 2*pos (p+2) := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ h
    linarith only [sq h,sq (show 0 < p+2 by positivity),
      mul_le_mul_of_nonneg_right (show p+2 ≤ 4*p by linarith) (sq_nonneg (pos (p+2)))]
  have h₂ : pos (p-1) ≤ 2*pos p := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hd
    linarith only [sq h,sq hd,
      mul_le_mul_of_nonneg_right (show p ≤ 4*(p-1) by linarith) (sq_nonneg (pos p))]
  refine ⟨ha,hab,hbc,hcd,hu,h₁,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (hc.trans hcd)
    have hg := diff hd (show 0 < p+2 by positivity)
    rw [show p+2-(p-1) = 3 by ring] at hg
    have h₃ : pos (p-1)*pos (p+2)^2 ≤ 2*pos p*pos p^2 := by
      have h := hab.le.trans hbc.le
      gcongr
    linarith only [hg,mul_le_mul_of_nonneg_left h₃ (hc.trans hcd).le,
      mul_nonneg ha.le (sub_nonneg.mpr (hab.trans (hbc.trans hcd)).le)]
  · have h₃ := lower_step (show 0 < p+1 by positivity)
    rw [show p+1+1 = p+2 by ring] at h₃
    linarith only [h₃,pow_le_pow_left₀ hc.le h₁ 3]
  have h₃ := lower_step hd
  rw [sub_add_cancel] at h₃
  linarith

end OracleCount.Penalised.Extreme.Fast.PressureWindow
