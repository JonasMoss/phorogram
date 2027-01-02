module
public import Patterns.EqualPhase
import Mathlib.Tactic

/-! # Bounds for the best and worst phases

See oracle/notes/split-patterns.md, §4.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory ProbabilityTheory Filter Set Real HaarRisk
open scoped NNReal Topology

open Template
variable {Q : Pattern} {P : ℝ → ℝ}

def upper : ℝ := (3/4 : ℝ)^(2/3 : ℝ)
def lower (k : ℝ) : ℝ := (k-√(k/2))/(12*k)^(1/3:ℝ)

theorem cube {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem upper_cube : upper^3 = (3/4:ℝ)^2 := by
  rw [upper,← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem upper_lt : upper < 0.826 := by
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  rw [upper_cube]
  norm_num

theorem best_phase (hu : Uniform Q) (hp : Profile (base Q) P) :
    P (log (6^(1/3:ℝ))) ≤ upper := by
  let h := (6:ℝ)^(1/3:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have he : h^3 = 6 := cube (by norm_num)
  have hb : B h = 1/2 := by rw [B,he]; norm_num
  refine (phase_upper hu hp hh).trans ((div_le_iff₀ hh).mpr ?_)
  have e : cost Q h ≤ B h + 1 :=
    (integral_mono (value_int _ _) (whole_int _) (value_le Q hh)).trans_eq (whole_mean _)
  apply e.trans
  rw [hb]
  by_contra! hl
  have hz : 0 ≤ upper*h := by unfold upper; positivity
  have hc := pow_lt_pow_left₀ hl hz (by decide : 3 ≠ 0)
  rw [mul_pow,he,upper_cube] at hc
  norm_num at hc

theorem at_k (Q : Pattern) :
    excess Q Q.k + margin Q ≤ √((Q.k:ℝ)/2) := by
  let s := √((Q.k:ℝ)/2)
  have hs : s^2 = (Q.k:ℝ)/2 := Real.sq_sqrt (by positivity)
  have hz : 0 ≤ s := sqrt_nonneg _
  have ht := excess_bound Q Q.k (2*s)
  apply le_trans (add_le_add_right (margin_le Q) _)
  apply le_of_mul_le_mul_left _ (show 0 < 4*((Q.k:ℝ)-(Q.k-1)+2*s) by linarith)
  change 4*_ * _ ≤ 4*_ * s
  nlinarith only [ht,hs,hz]

theorem worst_phase (hu : Uniform Q) (hp : Profile (base Q) P) :
    lower Q.k ≤ P (log ((12*(Q.k:ℝ))^(1/3:ℝ))) := by
  let h := (12*(Q.k:ℝ))^(1/3:ℝ)
  have hk := kpos Q
  have hh : 0 < h := by unfold h; positivity
  have hb : B h = Q.k := by
    unfold B h
    rw [cube (by positivity)]
    ring
  refine le_trans ?_ (phase_lower hu hp hh hb.ge)
  have e := cost_lower hu hh
  rw [hb] at e
  apply div_le_div_of_nonneg_right _ hh.le
  linarith only [at_k Q,e]

theorem five {k : ℝ} (hk : 5 ≤ k) : 0.826 < lower k := by
  have hz : 0 < k := by linarith
  have hs : √(k/2) ≤ (8/25)*k := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  rw [lower,lt_div_iff₀ (by positivity)]
  refine lt_of_lt_of_le (b := 17/25*k) ?_ (by linarith)
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  rw [mul_pow,cube (by positivity)]
  nlinarith only [hz,mul_nonneg hz.le (show 0 ≤ k^2 - 25 by nlinarith)]

theorem four (hu : Uniform Q) (hp : Profile (base Q) P) (hk : Q.k = 4) :
    0.85 < P (log (72^(1/3:ℝ))) := by
  let h := (72:ℝ)^(1/3:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have he : h^3 = 72 := cube (by norm_num)
  have hl : h < 4.17 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [he]; norm_num)
  have hb : B h = 6 := by rw [B,he]; norm_num
  have ev := cost_lower hu hh
  have et := excess_bound Q 6 1
  rw [hb,hk] at ev
  rw [hk] at et
  refine lt_of_lt_of_le ?_ (phase_lower hu hp hh (by rw [hb,hk]; norm_num))
  rw [lt_div_iff₀ hh, margin, hk]
  norm_num at ev et ⊢
  linarith only [et,ev,hl]

end OracleCount.Patterns.Equal
