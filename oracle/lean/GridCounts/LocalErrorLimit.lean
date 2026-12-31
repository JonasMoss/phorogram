module
public import GridCounts.LocalError
public import GridCounts.ConeSampleExample
import Mathlib.Tactic

/-! # Vanishing error for windows of mass O(1/T)

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The squared
shift relative to the smoothing scale consists of a term of order
1/(T b)³ from the inside and a term of order 1/T from the fillers.
-/

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem localError_scale {n : ℕ} {b T C c d R D : ℝ} (hn : 0 < (n:ℝ)) (ht : 0 < T)
    (hc : 0 < c) (hd : 0 < d) (hb : 0 < b) :
    localError n (C/T) (c*b) d (R/(T*b)) (D*b) =
      5*C/T + 8/√((n:ℝ)/2*(c*b)) +
        8/d * √((4*C*R^2/c)/(T*b)^3 + (4*C*D/c)/T) := by
  have he : (4*C*R^2/c)/(T*b)^3 + (4*C*D/c)/T =
      (n:ℝ) * (C/T) * (2*(R/(T*b))^2 + 2*(D*b)) / ((n:ℝ)/2*(c*b)) := by
    field_simp
    ring
  rw [he,sqrt_div' _ (by positivity),localError]
  field_simp
  ring

theorem localError_tendsto {b : ℕ → ℝ} {C c d R D : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hb : ∀ᶠ n in atTop, 0 < b n) (htb : Tendsto (fun n => cubeTime n * b n) atTop atTop) :
    Tendsto (fun n => localError n (C/cubeTime n) (c*b n) d
      (R/(cubeTime n*b n)) (D*b n)) atTop (𝓝 0) := by
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have h1 := ht.eventually (eventually_gt_atTop 1)
  have hnb : Tendsto (fun n : ℕ => (n:ℝ)/2*(c*b n)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ((htb.atTop_mul_const hc).atTop_div_const two_pos)
    filter_upwards [h1,hb] with n hn hb'
    have hle : cubeTime n ≤ (n:ℝ) := by
      rw [← cubeTime_cube]
      exact le_self_pow₀ hn.le (by decide)
    calc
      _ ≤ (n:ℝ) * b n * c / 2 := by gcongr
      _ = _ := by ring
  have h3 := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp htb
  have hs := ((h3.const_div_atTop (4*C*R^2/c)).add (ht.const_div_atTop (4*C*D/c))).sqrt
  have h := ((ht.const_div_atTop (5*C)).add
    ((tendsto_sqrt_atTop.comp hnb).const_div_atTop 8)).add (hs.const_mul (8/d))
  simp only [zero_add,sqrt_zero,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [h1,hb,eventually_gt_atTop 0] with n hn hb' hn'
  exact (localError_scale (Nat.cast_pos.mpr hn') (zero_lt_one.trans hn) hc hd hb').symm

end OracleCount.GridCone
