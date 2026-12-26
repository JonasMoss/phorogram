module
public import RegularSecond.Spline.Local

/-! # The two pilot scales

On the menu the criterion error is small against m₀/n. Within a
factor of m₀ it is small against γₙ, with no spare power of n. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Pilot
open Spline

variable {A B c p ε : ℝ} {v : ℝ → ℝ} {m n : ℕ}

/-- The slope error must be little-o in probability at this scale. -/
def rate (n : ℕ) := (n:ℝ)^(-(1/6):ℝ) * √(log n)

def price (A : ℝ) (n m : ℕ) :=
  2 * (2 / (n:ℝ) + 4*A / (m:ℝ)^2 + 10 / √(m*n))

def scale (B : ℝ) (v : ℝ → ℝ) (n : ℕ) :=
  B * √(bestCount v n * log (bestCount v n)) / n

private def coeff (A c : ℝ) := 2 * (2 + 4*A*c^2 + 10 * √c)

private theorem price_ord (hA : 0 ≤ A) (hn : 0 < n) (hp : p ≤ 1/3)
    (hm : Spline.Ord n (m:ℝ)⁻¹ c (-p)) :
    Spline.Ord n (price A n m) (coeff A c) (-(2*p)) := by
  have hn0 : (0:ℝ) < n := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hi : Spline.Ord n (n:ℝ)⁻¹ 1 (-1) := by simp [Spline.Ord,rpow_neg_one]
  have h2 : Spline.Ord n 2 2 0 := Spline.Ord.const (by norm_num)
  have h4 : Spline.Ord n (4*A) (4*A) 0 := Spline.Ord.const (by positivity)
  have h10 : Spline.Ord n 10 10 0 := Spline.Ord.const (by norm_num)
  have h := h2.mul hn0 (((h2.mul hn0 hi).add hn1 (h4.mul hn0 (hm.pow hn0 2))
    (c := -(2*p)) (by linarith) (by norm_num; linarith)).add hn1
      (h10.mul hn0 ((hm.mul hn0 hi).sqrt hn0)) (c := -(2*p)) le_rfl (by linarith))
  have eq : √((m:ℝ)⁻¹ * (n:ℝ)⁻¹) = (√(m*n))⁻¹ := by rw [← mul_inv,Real.sqrt_inv]
  simpa only [coeff,price,div_eq_mul_inv,mul_one,eq,inv_pow,zero_add] using h

theorem price_menu (hA : 0 ≤ A) (hv : 0 < slopeEnergy v) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n, price A n m * rate n ≤ ε * (bestCount v n / n) := by
  let c := (slopeEnergy v / 6) ^ (1/3:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hs := ord_small (coeff A 1 * (1*1))
    (by norm_num : -(2*(1/3-1/100:ℝ)) + (-(1/6)+1/100) < -(2/3)) (mul_pos hε hc)
  filter_upwards [hs,menu_ord,eventually_log_le (1/2) (by norm_num : (0:ℝ) < 1/100) one_pos,
    eventually_gt_atTop 0] with n ho hmenu hl hn m hm
  have hn0 : (0:ℝ) < n := by positivity
  have ht : Spline.Ord n (√(log n)) 1 (1/100) := ⟨by positivity, by rw [sqrt_eq_rpow]; exact hl⟩
  have hr := (Spline.Ord.self hn0 (-(1/6))).mul hn0 ht
  refine (ho _ ((price_ord hA hn (by norm_num) (hmenu m hm).2.2).mul hn0 hr)).trans_eq ?_
  rw [bestCount_eq hv,show (-(2/3):ℝ) = 1/3 - 1 by norm_num,rpow_sub_one hn0.ne']
  unfold c; ring

theorem price_near (hA : 0 ≤ A) (hv : 0 < slopeEnergy v) (hB : 0 < B) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ m, CloseTo v n m →
      price A n m * (δ * rate n) ≤ ε * scale B v n := by
  let c := (slopeEnergy v / 6) ^ (1/3:ℝ)
  have hc : 0 < c := by unfold c; positivity
  let L := coeff A (c/2)⁻¹
  have hL : 0 < L := by unfold L coeff; positivity
  let δ := min 1 (ε*B*√c / (2*L))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 2*L*δ ≤ ε*B*√c := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  filter_upwards [log_le_bestCount hv,eventually_gt_atTop 0] with n hl hn m hm
  have hn0 : (0:ℝ) < n := by positivity
  have hm' : c/2 * (n:ℝ)^(1/3:ℝ) ≤ m := by
    have ht := (abs_le.mp hm).1
    rw [bestCount_eq hv] at ht
    unfold c; linarith
  have hb := (price_ord hA hn (le_refl _) (Spline.Ord.inv hn0 (half_pos hc) hm')).2
  have hlog : √(log n) ≤ 2*√(log (bestCount v n)) := by
    have ht := sqrt_le_sqrt hl
    rwa [sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show √(4:ℝ) = 2 by norm_num] at ht
  let Y := √(log (bestCount v n))
  have hM := bestCount_pos hv hn
  calc
    _ ≤ L * (n:ℝ)^(-(2*(1/3)):ℝ) * (δ * ((n:ℝ)^(-(1/6):ℝ) * (2*Y))) := by
      unfold rate; gcongr
    _ = 2*L*δ * ((n:ℝ)^(-(5/6):ℝ)*Y) := by
      rw [show (-(5/6):ℝ) = -(2*(1/3)) + -(1/6) by norm_num,rpow_add hn0]
      ring
    _ ≤ ε*B*√c * ((n:ℝ)^(-(5/6):ℝ)*Y) := by gcongr
    _ = ε * scale B v n := by
      rw [five_sixths hv hn,scale,sqrt_mul hM.le]
      change ε * B * √c * ((√c)⁻¹ * (√(bestCount v n) / n) * Y) = _
      unfold Y
      field_simp

end OracleCount.RegularSecond.Pilot
