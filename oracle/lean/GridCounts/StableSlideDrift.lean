module
public import GridCounts.StableSlideMove
public import GridCounts.StableCellOsc
import Mathlib.Tactic

/-! # Controlling the drift after removing a short segment

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The residual increment is the total increment of the cell minus the
increment of the segment. On a good cell three sampled heights control
this difference, and the remaining duration is at least half the cell.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem drift_size {L d H h v R Y : ℝ} (hL : 0 < L) (hR : 1 ≤ R)
    (_hh : 0 < h) (hsmall : 1024*R^2*h ≤ L) (hd : 0 ≤ d) (hd' : d ≤ 2*h)
    (hH : H ≤ L/2) (hv : |v| * √L ≤ 1) (hY : |Y| ≤ 3*R*√L) :
    d*(v-Y/(L-H))^2 ≤ 1 := by
  have hr := zero_lt_one.trans_le hR
  have hhalf : L/2 ≤ L-H := by linarith only [hH]
  have hres : |Y/(L-H)| * √L ≤ 6*R := by
    have hpos := (half_pos hL).trans_le hhalf
    rw [abs_div,abs_of_pos hpos,div_mul_eq_mul_div,div_le_iff₀ hpos]
    refine (mul_le_mul_of_nonneg_right hY (sqrt_nonneg L)).trans ?_
    rw [mul_assoc,mul_self_sqrt hL.le]
    linarith only [mul_le_mul_of_nonneg_left hhalf hr.le]
  have ht : |v-Y/(L-H)| * √L ≤ 7*R := by
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (sqrt_nonneg L)).trans ?_
    rw [add_mul]
    linarith only [hv,hres,hR]
  have hs := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,sq_abs,sq_sqrt hL.le] at hs
  apply le_of_mul_le_mul_right _ hL
  rw [one_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hs hd).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg (7*R)),hsmall,hL]

theorem slide_drift_pair {b L a z H h u v R : ℝ} {w : Path × Path} (hb : 0 ≤ b)
    (hL : 0 < L) (hR : 1 ≤ R) (hh : 0 < h) (hsmall : 1024*R^2*h ≤ L)
    (ha : b ≤ a) (haz : a ≤ z) (hz : z-a ≤ 2*h) (hH₀ : 0 ≤ H) (hH : H ≤ L/2) (ha' : a+H ≤ b+L)
    (h₁ : b+L ∈ latticeSites 0 u) (h₂ : a ∈ latticeSites 0 u) (h₃ : a+H ∈ latticeSites 0 u)
    (hv : |v| * √L ≤ 1) (hgood : ¬cellOsc u b L R (linePath w)) :
    (z-a)*(v - slideResidual b (b+L-H) H (slidePiece a H w) (outsideTrace b (b+L-H+H) w))^2 ≤ 1 := by
  have hH' : 0 ≤ H := hH₀
  have ho (t) (ht : t ∈ latticeSites 0 u) (hl : b ≤ t) (hr : t ≤ b+L) :
      |linePath w t-linePath w b| ≤ R*√L :=
    le_of_not_gt fun h => hgood ⟨t,⟨ht,hl,hr⟩,h.le⟩
  have h₁' := ho _ h₁ (le_add_of_nonneg_right hL.le) le_rfl
  have h₂' := ho _ h₂ ha ((le_add_of_nonneg_right hH').trans ha')
  have h₃' := ho _ h₃ (ha.trans (le_add_of_nonneg_right hH')) ha'
  rw [slideResidual,sub_add_cancel,outsideTrace_of_ge (lt_add_of_pos_right b hL) le_rfl,
    outsideTrace_of_le hb le_rfl,sub_sub_sub_cancel_right,slidePiece,max_eq_right hH',
    min_self,show b+L-H-b = L-H by ring]
  refine drift_size hL hR hh hsmall (sub_nonneg.mpr haz) hz hH hv ?_
  rw [← sub_sub_sub_cancel_right (linePath w (a+H)) (linePath w a) (linePath w b)]
  refine (abs_sub _ _).trans ((add_le_add h₁' ((abs_sub _ _).trans (add_le_add h₃' h₂'))).trans_eq ?_)
  ring

theorem slide_drift {b L a z H h u v R : ℝ} {w : Path × Path} (hb : 0 ≤ b)
    (hL : 0 < L) (hR : 1 ≤ R) (hh : 0 < h) (hsmall : 1024*R^2*h ≤ L)
    (ha : b ≤ a) (haz : a ≤ z) (hz : z-a ≤ 2*h) (hH : H = 4*h) (ha' : a+H ≤ b+L)
    (h₁ : b+L ∈ latticeSites 0 u) (h₂ : a ∈ latticeSites 0 u) (h₃ : a+H ∈ latticeSites 0 u)
    (hv : |v| * √L ≤ 1) (hgood : ¬cellOsc u b L R (linePath w)) :
    (z-a)*(v - slideResidual b (b+L-H) H (slidePiece a H w) (outsideTrace b (b+L-H+H) w))^2 ≤ 1 := by
  have hh' := mul_le_mul_of_nonneg_right (one_le_pow₀ hR (n := 2)) hh.le
  exact slide_drift_pair hb hL hR hh hsmall ha haz hz (by linarith only [hh,hH])
    (by linarith only [hh',hsmall,hH,hh]) ha' h₁ h₂ h₃ hv hgood

end OracleCount.GridCone
