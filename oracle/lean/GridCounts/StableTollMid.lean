module
public import GridCounts.StableTollRunRate
import Mathlib.Tactic

/-! # A quadratic exchange bound at the midpoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Send both crossed edges through the second interpolant at the
first midpoint. The squared slope cost there counts a single height gap.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a b c d H T v P : ℝ} {W : ℝ → ℝ}

/-- Redirect a segment of slope s and length r after adding a half
edge of length t. The new secant has the smaller squared integral. -/
private theorem toll_secant {r t z s : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    (z+r*s)^2/(t+r) ≤ z^2/t + r*s^2 := by
  have hh := mul_nonneg hr (sq_nonneg (z-t*s))
  field_simp
  linarith only [hh]
theorem toll_mid_energy (h : a < b) (h' : c < d) (hl : c ≤ (a+b)/2) (hr : (a+b)/2 ≤ d) :
    (W d-W a)^2/(d-a) + (W b-W c)^2/(b-c) -
      ((W b-W a)^2/(b-a) + (W d-W c)^2/(d-c)) ≤
    4*(splitChord W ((a+b)/2) c d - splitChord W ((a+b)/2) a b)^2/(b-a) := by
  let t := (b-a)/2
  let u := (a+b)/2-c
  let r := d-(a+b)/2
  let s := (W d-W c)/(d-c)
  let Z := splitChord W ((a+b)/2) c d
  have ht : 0 < t := by unfold t; linarith
  have hd := sub_pos.mpr h'
  have h₁ := toll_secant (z:=Z-W a) (s:=s) ht (show 0 ≤ r from sub_nonneg.mpr hr)
  have h₂ := toll_secant (z:=W b-Z) (s:=s) ht (show 0 ≤ u from sub_nonneg.mpr hl)
  have h₃ : Z-W a+r*s = W d-W a := by
    unfold Z splitChord r s
    field_simp
    ring
  have h₄ : W b-Z+u*s = W b-W c := by unfold Z splitChord u s; ring
  rw [h₃,show t+r = d-a by unfold t r; ring] at h₁
  rw [h₄,show t+u = b-c by unfold t u; ring] at h₂
  have h₅ : r*s^2+u*s^2 = (W d-W c)^2/(d-c) := by
    rw [← add_mul,show r+u = d-c by unfold r u; ring]
    unfold s
    field_simp
  have h₆ : splitChord W ((a+b)/2) a b = W a+(W b-W a)/2 := by
    unfold splitChord
    rw [show (a+b)/2-a = (b-a)/2 by ring]
    have := sub_pos.mpr h
    field_simp
  have h₇ : (Z-W a)^2/t+(W b-Z)^2/t-(W b-W a)^2/(b-a) =
      4*(Z-(W a+(W b-W a)/2))^2/(b-a) := by
    have := sub_pos.mpr h
    unfold t
    field_simp
    ring
  rw [h₆]
  unfold Z at *
  linarith only [h₁,h₂,h₅,h₇]

theorem toll_mid_cross (h : a < b) (h' : c < d) (hl : c ≤ (a+b)/2) (hr : (a+b)/2 ≤ d)
    (hu : d-c ≤ 2*(b-a)) (hc : |c-a| * (b-a) ≤ 4*H) (hd : |d-b| * (b-a) ≤ 4*H)
    (he : |splitChord W ((a+b)/2) a b - splitChord W ((a+b)/2) c d| ≤ H) (v : ℝ) :
    visitCrossFee (fee W id v) a b c d * (b-a) ≤ 16*H^2 := by
  have ht := sub_pos.mpr h
  have h₀ := (abs_nonneg _).trans he
  have hp : (c-a)*(d-b)*(b-a)^2 ≤ 16*H^2 := by
    have h₁ := mul_le_mul hc hd (by positivity) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self ((c-a)*(d-b))) (sq_nonneg (b-a))
    rw [abs_mul] at h₂
    linarith only [h₁,h₂]
  have hh : (c-a)*(d-b)*(b-a+d-c)*(b-a) ≤ 48*H^2 := by
    apply le_of_mul_le_mul_right _ ht
    have hv : 0 ≤ b-a+d-c := by linarith
    have h₁ := mul_le_mul_of_nonneg_right hp hv
    linarith only [h₁,mul_le_mul_of_nonneg_left hu (sq_nonneg H)]
  have hq := (le_div_iff₀ ht).mp (toll_mid_energy (W:=W) h h' hl hr)
  rw [abs_sub_comm] at he
  have hq' := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hq'
  simp only [visitCrossFee,fee,energy,targetBias_id h,targetBias_id h',
    targetBias_id (by linarith : a < d),targetBias_id (by linarith : c < b)]
  linarith only [hq,hq',hh]

end OracleCount.GridCone
