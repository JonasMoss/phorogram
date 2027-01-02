module

public import BrownianRange.Lower
public import BrownianRange.BothSigns
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The lower bound 0.11826 < C -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open SharpRisk

/-- A polynomial above k²/(1-L(1-2k)) on [0,1/4] for L = 33/40. It touches this function at
4k = 19/100, 27/50 and 87/100, and meets it at 1/4. -/
private def dom (k : ℝ) : ℝ := ((51450176670892740180)*k^1 + (46860098311609762592000)*k^2 + (-342480261195090110400000)*k^3 + (1836792292568808960000000)*k^4 + (-6450053645274624000000000)*k^5 + (12972040316928000000000000)*k^6 + (-11220899880960000000000000)*k^7) / 8916714419322527497223

private theorem dom_ge (k : ℝ) (hk : k ∈ Icc (0:ℝ) (1/4)) : k^2 ≤ dom k * (1 - 33/40*(1-2*k)) := by
  have e : dom k * (1 - 33/40*(1-2*k)) - k^2 = k * ((1-4*k) *
      ((4*k-19/100)*(4*k-27/50)*(4*k-87/100))^2 * (1130034472875000000000/8916714419322527497223)) := by
    unfold dom; ring
  have h : 0 ≤ 1-4*k := by linarith [hk.2]
  have := hk.1
  rw [← sub_nonneg, e]; positivity

private theorem mom1 : ∫ p in (0:ℝ)..1, (p*(1-p))^1 = 1/6 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun p : ℝ => (1/2)*p^2 + (-1/3)*p^3) (fun p _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · norm_num
  · have h (n : ℕ) (c : ℝ) := (hasDerivAt_pow n p).const_mul c
    refine ((h 2 (1/2)).add (h 3 (-1/3))).congr_deriv ?_
    norm_num; ring

private theorem mom2 : ∫ p in (0:ℝ)..1, (p*(1-p))^2 = 1/30 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun p : ℝ => (1/3)*p^3 + (-2/4)*p^4 + (1/5)*p^5) (fun p _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · norm_num
  · have h (n : ℕ) (c : ℝ) := (hasDerivAt_pow n p).const_mul c
    refine (((h 3 (1/3)).add (h 4 (-2/4))).add (h 5 (1/5))).congr_deriv ?_
    norm_num; ring

private theorem mom3 : ∫ p in (0:ℝ)..1, (p*(1-p))^3 = 1/140 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun p : ℝ => (1/4)*p^4 + (-3/5)*p^5 + (3/6)*p^6 + (-1/7)*p^7) (fun p _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · norm_num
  · have h (n : ℕ) (c : ℝ) := (hasDerivAt_pow n p).const_mul c
    refine ((((h 4 (1/4)).add (h 5 (-3/5))).add (h 6 (3/6))).add (h 7 (-1/7))).congr_deriv ?_
    norm_num; ring

private theorem mom4 : ∫ p in (0:ℝ)..1, (p*(1-p))^4 = 1/630 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun p : ℝ => (1/5)*p^5 + (-4/6)*p^6 + (6/7)*p^7 + (-4/8)*p^8 + (1/9)*p^9) (fun p _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · norm_num
  · have h (n : ℕ) (c : ℝ) := (hasDerivAt_pow n p).const_mul c
    refine (((((h 5 (1/5)).add (h 6 (-4/6))).add (h 7 (6/7))).add (h 8 (-4/8))).add (h 9 (1/9))).congr_deriv ?_
    norm_num; ring

private theorem mom5 : ∫ p in (0:ℝ)..1, (p*(1-p))^5 = 1/2772 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun p : ℝ => (1/6)*p^6 + (-5/7)*p^7 + (10/8)*p^8 + (-10/9)*p^9 + (5/10)*p^10 + (-1/11)*p^11) (fun p _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · norm_num
  · have h (n : ℕ) (c : ℝ) := (hasDerivAt_pow n p).const_mul c
    refine ((((((h 6 (1/6)).add (h 7 (-5/7))).add (h 8 (10/8))).add (h 9 (-10/9))).add (h 10 (5/10))).add (h 11 (-1/11))).congr_deriv ?_
    norm_num; ring

private theorem mom6 : ∫ p in (0:ℝ)..1, (p*(1-p))^6 = 1/12012 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun p : ℝ => (1/7)*p^7 + (-6/8)*p^8 + (15/9)*p^9 + (-20/10)*p^10 + (15/11)*p^11 + (-6/12)*p^12 + (1/13)*p^13) (fun p _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · norm_num
  · have h (n : ℕ) (c : ℝ) := (hasDerivAt_pow n p).const_mul c
    refine (((((((h 7 (1/7)).add (h 8 (-6/8))).add (h 9 (15/9))).add (h 10 (-20/10))).add (h 11 (15/11))).add (h 12 (-6/12))).add (h 13 (1/13))).congr_deriv ?_
    norm_num; ring

private theorem mom7 : ∫ p in (0:ℝ)..1, (p*(1-p))^7 = 1/51480 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun p : ℝ => (1/8)*p^8 + (-7/9)*p^9 + (21/10)*p^10 + (-35/11)*p^11 + (35/12)*p^12 + (-21/13)*p^13 + (7/14)*p^14 + (-1/15)*p^15) (fun p _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · norm_num
  · have h (n : ℕ) (c : ℝ) := (hasDerivAt_pow n p).const_mul c
    refine ((((((((h 8 (1/8)).add (h 9 (-7/9))).add (h 10 (21/10))).add (h 11 (-35/11))).add (h 12 (35/12))).add (h 13 (-21/13))).add (h 14 (7/14))).add (h 15 (-1/15))).congr_deriv ?_
    norm_num; ring

private theorem dom_int : 12 * ∫ p in (0:ℝ)..1, dom (p*(1-p)) < 0.7737366 := by
  have i (n : ℕ) (c : ℝ) : IntervalIntegrable (fun p : ℝ => c * (p*(1-p))^n) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold dom
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((((((i 1 _).add (i 2 _)).add (i 3 _)).add (i 4 _)).add (i 5 _)).add
      (i 6 _)) (i 7 _),
    intervalIntegral.integral_add (((((i 1 _).add (i 2 _)).add (i 3 _)).add (i 4 _)).add (i 5 _)) (i 6 _),
    intervalIntegral.integral_add ((((i 1 _).add (i 2 _)).add (i 3 _)).add (i 4 _)) (i 5 _),
    intervalIntegral.integral_add (((i 1 _).add (i 2 _)).add (i 3 _)) (i 4 _),
    intervalIntegral.integral_add ((i 1 _).add (i 2 _)) (i 3 _),
    intervalIntegral.integral_add (i 1 _) (i 2 _)]
  simp only [intervalIntegral.integral_const_mul, mom1, mom2, mom3, mom4, mom5, mom6, mom7]
  norm_num

/-- **C is larger than 0.11826.** -/
theorem sharpC_gt : (0.11826:ℝ) < sharpC := by
  have hmn : 2*1000000 ≤ 1000000000000 := by norm_num
  have hH : (0:ℝ) < 3.60333 := by norm_num
  have hD := mid_nonempty hmn
  have hw : PriceBound (mid 1000000 1000000000000) hD 3.60333 (4.24905/3.60333^2) := fun T t ht htT => by
    refine (price_upper hD (fun d hd => mid_mem (by norm_num) d hd) hH ht htT).trans
      ((upper_mean (by norm_num) hmn hH).trans (ENNReal.ofReal_le_ofReal ?_))
    have hp : (3.141592:ℝ)^2 < π^2 := pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at hp ⊢
    linarith
  have := lower_bound (b := 0.3155) (L := 33/40) (by norm_num) (by norm_num) (by norm_num) hD
    (by norm_num) hw (P := dom) (by unfold dom; fun_prop) dom_ge (by
      have := dom_int
      calc _ ≤ (0.3155:ℝ)^2*3.60333^2*0.7737366 := by gcongr
        _ ≤ 1 := by norm_num)
  norm_num at this ⊢
  linarith

end OracleCount.BrownianRange
