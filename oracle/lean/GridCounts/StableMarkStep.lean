module
public import GridCounts.StableMark
import Mathlib.Tactic

/-! # One Gaussian width factor for a marked turn

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Each width supplies a factor (1+z)² for its left
neighbor. The remaining factors and any mark pay for the
current turn and leave the same reserve for the next width.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Real

variable {z y a t : ℝ} {x : ℕ → ℝ} {i : ℕ}

private theorem mark_sqrt (hz : 0 < z) (hy : 0 < y) :
    √y ≤ (1+z)^2*(1+y)^2*(1+1/√z) ∧
    (z+y+1/√z+1/√y)*√y ≤ 2*((1+z)^2*(1+y)^2*(1+1/√z)) := by
  let B := (1+z)^2*(1+y)*(1+1/√z)
  have hA : (1+z)*(1+y)*(1+1/√z) ≤ B := by
    unfold B
    gcongr
    nlinarith
  have hu : z+y+1/√z ≤ B := by
    refine le_trans ?_ hA
    have h : 0 ≤ (z+y+z*y)*(1/√z) := by positivity
    linarith only [h,mul_pos hz hy]
  have h₁ : 1 ≤ B := by
    exact le_trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (le_add_of_nonneg_right (by positivity))) hA
  have h₂ : √y ≤ 1+y := by
    nlinarith only [sq_nonneg (√y-1),sq_sqrt hy.le,hy]
  have he : (1+z)^2*(1+y)^2*(1+1/√z) = B*(1+y) := by unfold B; ring
  rw [he,add_mul,one_div_mul_cancel (sqrt_pos.mpr hy).ne']
  have h₃ : 1+y ≤ B*(1+y) := le_mul_of_one_le_left (by positivity) h₁
  exact ⟨h₂.trans h₃,by linarith only [mul_le_mul hu h₂ (sqrt_nonneg _) (by linarith only [h₁]),
    hy,h₃]⟩

private theorem mark_step_raw (ht : 0 < t) (ha : 0 < a) (hz : 0 < z) (hy : 0 < y)
    (p : Prop) [Decidable p] :
    (1+z)^2 * (2 * (if p then a/t^2 else (z+y+1/√z+1/√y)/t^2) * (√y/t)) ≤
      10 * (if p then a else 1) * ((1+z)^6*markMass t z) * (1+y)^2 := by
  obtain ⟨h₁,h₂⟩ := mark_sqrt hz hy
  have h₃ : 0 < (1+z)^2*(1+y)^2*(1+1/√z) := by positivity
  have h (b c : ℝ) (hbc : b*√y ≤ 5*c*((1+z)^2*(1+y)^2*(1+1/√z))) :
      (1+z)^2 * (2 * (b/t^2) * (√y/t)) ≤ 10*c*((1+z)^6*markMass t z)*(1+y)^2 := by
    have h' := mul_le_mul_of_nonneg_left hbc (show 0 ≤ 2*(1+z)^2/t^3 by positivity)
    convert h' using 1
    · ring
    · unfold markMass
      field_simp
      ring
  by_cases hp : p
  · rw [ite_eq_left hp,ite_eq_left hp]
    apply h
    linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,mul_pos ha h₃]
  · rw [ite_eq_right hp,ite_eq_right hp]
    apply h
    linarith only [h₂,h₃]

theorem markBound_step (ht : 0 < t) (ha : 0 < a) (P : Finset ℕ)
    (hx : x i < x (i+1)) (hy : x (i+1) < x (i+2)) :
    (1+markWidth t x i)^2 * (2*markBound t a P x i*√(x (i+2)-x (i+1))) ≤
      10 * (if i ∈ P then a else 1) * ((1+markWidth t x i)^6 * markMass t (markWidth t x i)) *
        (1+markWidth t x (i+1))^2 := by
  have h : √(markWidth t x (i+1))/t = √(x (i+2)-x (i+1)) := by
    rw [markWidth,sqrt_mul (sub_pos.mpr hy).le,sqrt_sq ht.le,mul_div_cancel_right₀ _ ht.ne']
  rw [← h]
  exact mark_step_raw ht ha (markWidth_pos ht hx) (markWidth_pos ht hy) (i ∈ P)

end OracleCount.GridCone
