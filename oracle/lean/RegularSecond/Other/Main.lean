module
public import RegularSecond.Other.Tail

/-! # The alternative spline criterion is close on the whole menu

For J at most a fixed multiple of n^(1/4-α), the difference between
the two criteria is bounded by n^(-5/6-α), except on an event of
probability at most 2/n³. Only H¹ is used for this step. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Other

open Spline

variable {f f' : ℝ → ℝ} {m J n : ℕ} {F C α : ℝ}

private theorem orders (hA : 0 < slopeEnergy f') (ha : 0 < α) (_hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ J : ℕ, (J:ℝ) ≤ C * (n:ℝ) ^ (1/4-α) →
      196 * J ≤ n ∧ ∀ m ∈ menu n, 2 * (size n J m)^2 + 24 * slopeEnergy f' * J^2 / m^4 ≤
        (n:ℝ) ^ (-(5/6+α)) := by
  let A := slopeEnergy f'
  let K := 72 * 1^2 * C^3 * 1^2 * 1 + 24*A*C^2*1^4
  have hk := ord_small K (a := -(5/6 + 4*α/3)) (b := -(5/6+α)) (by linarith)
    (by norm_num : (0:ℝ) < 1)
  have hJ := ord_small C (a := 1/4-α) (b := 1) (by linarith)
    (by norm_num : (0:ℝ) < 1/196)
  filter_upwards [hk,hJ,menu_ge (by linarith : 1/3-α/8 < 1/3) 1,menu_pos,
    eventually_log_le 1 (by norm_num : (0:ℝ) < 1/100) one_pos,eventually_ge_atTop 1]
    with n h hJ hm hmp hlog hn J hJ'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have oJ : Spline.Ord n J C (1/4-α) := ⟨by positivity,hJ'⟩
  have hJ1 := hJ _ oJ
  rw [rpow_one] at hJ1
  refine ⟨by exact_mod_cast (show 196 * (J:ℝ) ≤ n by linarith),fun m hmn => ?_⟩
  have op : Spline.Ord n (m:ℝ)⁻¹ 1 (-(1/3-α/8)) :=
    by simpa using Spline.Ord.inv h0 one_pos (hm _ hmn)
  have on' : Spline.Ord n (n:ℝ)⁻¹ 1 (-1) := by
    simpa using Spline.Ord.inv h0 one_pos (x := n) (a := 1) (by simp)
  have ol : Spline.Ord n (log n) 1 (1/100) :=
    ⟨log_nonneg hn1, by rwa [rpow_one] at hlog⟩
  have cst (r : ℝ) (hr : 0 ≤ r) : Spline.Ord n r r 0 := Spline.Ord.const hr
  have o1 := ((((cst 72 (by norm_num)).mul h0 (ol.pow h0 2)).mul h0 (oJ.pow h0 3)).mul h0
    (op.pow h0 2)).mul h0 on'
  have o2 := ((cst (24*A) (by unfold A;positivity)).mul h0 (oJ.pow h0 2)).mul h0 (op.pow h0 4)
  have oh := h _ (o1.add hn1 o2 (by push_cast;linarith) (by push_cast;linarith))
  rw [one_mul] at oh
  refine le_trans (le_of_eq ?_) oh
  have hm0 : (0:ℝ) < m := by exact_mod_cast hmp m hmn
  unfold size A
  rw [div_pow,div_pow,mul_pow,sq_sqrt (by positivity)]
  field_simp;ring

/-- A uniform comparison for arbitrary resolutions in the stated range. -/
theorem correction_tail (hf : UnitH1 f f') (ha : 0 < α) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ J : ℕ, 0 < J → (J:ℝ) ≤ C * (n:ℝ) ^ (1/4-α) →
      sampleLaw f n {X | ∃ m ∈ menu n, (n:ℝ) ^ (-(5/6+α)) <
        |crit J m X - splineCrit J m X|} ≤ ENNReal.ofReal (2 / (n:ℝ)^3) := by
  filter_upwards [orders hf.nonuniform ha hC,joint_tail hf] with n h h' J hJ hj
  refine le_trans (measure_mono ?_) (h' J hJ (h J hj).1)
  rintro X ⟨m,hm,hx⟩
  exact ⟨m,hm,lt_of_le_of_lt ((h J hj).2 m hm) hx⟩

theorem correction (hf : UnitH1 f f') (ha : 0 < α) (_ha' : α ≤ 1/200) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ J : ℕ, 0 < J → (J:ℝ) ≤ C * (n:ℝ) ^ (1/4-α) →
      sampleLaw f n {X | ∃ m ∈ menu n, (n:ℝ) ^ (-(5/6+α)) <
        |crit J m X - splineCrit J m X|} ≤ ENNReal.ofReal ((n:ℝ)^(-(1/10):ℝ)) := by
  filter_upwards [correction_tail hf ha hC,eventually_ge_atTop 2]
    with n h hn J hJ hj
  refine (h J hJ hj).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  calc (2:ℝ) / n^3 ≤ (n:ℝ)/n^3 := by gcongr
       _ = (n:ℝ)^(-(2:ℝ)) := by rw [rpow_neg hn0.le,rpow_two];field_simp
       _ ≤ _ := rpow_le_rpow_of_exponent_le hn1 (by norm_num)

end OracleCount.RegularSecond.Other
