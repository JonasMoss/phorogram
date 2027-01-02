module

public import GridH1.ThreeBands

/-! Arithmetic lifting for three bands of independent widths. Only the
first band can leave a small-denominator certificate. -/

open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridMiddle GridFine

variable {ν h Q H u e K T M R₁ R₂ R₃ w₁ w₂ w₃ : ℝ}

private theorem lift_at_width {r p : ℕ} {R v : ℝ} (np : 0 < ν) (hp : 0 < H)
    (hr : 1 ≤ r) (hR : (r:ℝ) ≤ R) (close : |u*r-p| < 32/(r*H))
    (size : 64 ≤ v*ν*(r:ℝ)^2*H) : band ν R v u := by
  refine lift_denominator (p := p) hr hR ?_
  calc
    _ = |u*r-p|/(ν*r) := by
      rw [show u/ν-p/(ν*r) = (u*r-p)/(ν*r) by field_simp, abs_div,
        abs_of_pos (by positivity : 0 < ν*r)]
    _ ≤ 32/(r*H)/(ν*r) := div_le_div_of_nonneg_right close.le (by positivity)
    _ = 64/(ν*(r:ℝ)^2*H)/2 := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      simpa only [mul_assoc] using size

private theorem lift_with_exception {B : Prop}
    (hH : H = h*Q) (large : 64 ≤ H) (np : 0 < ν) (ep : 0 < e)
    (p₁ : 0 < R₁) (p₂ : 0 < R₂) (v₂ : 0 < w₂) (v₃ : 0 < w₃)
    (cut : 4/h ≤ R₃) (mid : 64 ≤ e*w₂*ν*R₁^2*H) (last : 64 ≤ e*w₃*ν*R₂^2*H)
    (first : ∀ r p : ℕ, 1 ≤ r → 1 ≤ p → |u*r-p| < 32/(r*H) →
      64 ≤ e*w₁*ν*(r:ℝ)^2*H ∨ B)
    (bad : BadHeight h Q u) :
    band ν R₁ (e*w₁) u ∨ band ν R₂ (e*w₂) u ∨ band ν R₃ (e*w₃) u ∨ B := by
  have hp : 0 < H := by linarith
  obtain ⟨r,p,hr,hr',pp,close⟩ := bad
  rw [← hH] at close
  rcases le_or_gt (r:ℝ) R₁ with a|a
  · rcases first r p hr pp close with size|ex
    · exact Or.inl (lift_at_width np hp hr a close size)
    exact Or.inr (Or.inr (Or.inr ex))
  right
  rcases le_or_gt (r:ℝ) R₂ with b|b
  · exact Or.inl (lift_at_width np hp hr b close (mid.trans (by gcongr)))
  exact Or.inr (Or.inl (lift_at_width np hp hr (hr'.trans cut) close (last.trans (by gcongr))))

/-- Denominators outside the three bands satisfy the capped site test. -/
theorem capped_three_bands
    (hH : H = h*Q) (large : 64 ≤ H) (np : 0 < ν) (ep : 0 < e)
    (p₁ : 0 < R₁) (p₂ : 0 < R₂) (v₁ : 0 < w₁) (v₂ : 0 < w₂) (v₃ : 0 < w₃)
    (cut : 4/h ≤ R₃) (mid : 64 ≤ e*w₂*ν*R₁^2*H) (last : 64 ≤ e*w₃*ν*R₂^2*H)
    (first : 64 ≤ e*w₁*K*T) (bad : BadHeight h Q u) :
    band ν R₁ (e*w₁) u ∨ band ν R₂ (e*w₂) u ∨ band ν R₃ (e*w₃) u ∨
      ∃ r p : ℕ, 1 ≤ r ∧ 1 ≤ p ∧ ν*(r:ℝ)^2 ≤ K*T/H ∧ |u*r-p| ≤ 32/(r*H) := by
  refine lift_with_exception hH large np ep p₁ p₂ v₂ v₃ cut mid last ?_ bad
  intro r p hr pp close
  rcases le_or_gt (ν*(r:ℝ)^2) (K*T/H) with small|big
  · exact Or.inr ⟨r,p,hr,pp,small,close.le⟩
  have hp : 0 < H := by linarith
  have hb := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hp).mp big).le
    (show 0 ≤ e*w₁ by positivity)
  left
  simpa only [mul_assoc] using
    (show 64 ≤ e*w₁*(K*T) by simpa only [mul_assoc] using first).trans hb

/-- A height ceiling supplies the first denominator bound without a cap. -/
theorem uncapped_three_bands
    (hH : H = h*Q) (large : 64 ≤ H) (np : 0 < ν) (ep : 0 < e)
    (p₁ : 0 < R₁) (p₂ : 0 < R₂) (_v₁ : 0 < w₁) (v₂ : 0 < w₂) (v₃ : 0 < w₃)
    (cut : 4/h ≤ R₃) (mid : 64 ≤ e*w₂*ν*R₁^2*H) (last : 64 ≤ e*w₃*ν*R₂^2*H)
    (first : 256*(M+1)^2*ν ≤ e*w₁*H) (height : u/ν ≤ M+1) (bad : BadHeight h Q u) :
    band ν R₁ (e*w₁) u ∨ band ν R₂ (e*w₂) u ∨ band ν R₃ (e*w₃) u := by
  suffices aux : band ν R₁ (e*w₁) u ∨ band ν R₂ (e*w₂) u ∨ band ν R₃ (e*w₃) u ∨ False by
    simpa only [or_false] using aux
  refine lift_with_exception hH large np ep p₁ p₂ v₂ v₃ cut mid last ?_ bad
  intro r p hr pp close
  have hp : 0 < H := by linarith
  have ro : (1:ℝ) ≤ r := by exact_mod_cast hr
  have near : |u*r-p| < 1/2 := close.trans_le ((div_le_iff₀ (by positivity)).mpr
    (by linarith [le_mul_of_one_le_left hp.le ro]))
  have ur : 1/2 ≤ u*r := by
    linarith [(abs_lt.mp near).1, show (1:ℝ) ≤ p by exact_mod_cast pp]
  have lo := ur.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ np).mp height)
    (Nat.cast_nonneg r))
  left
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) lo 2
  linarith only [sq, mul_le_mul_of_nonneg_right first (show 0 ≤ ν*(r:ℝ)^2 by positivity)]

end OracleCount.GridH1
