module

public import AlmostSure.Bins
import Mathlib.Tactic

/-! # Costs of bins and free cells

A bin costs as much as a free cell, plus a squared error of the number of observations. A free cell
is never more expensive than a constant fit, and it costs little if it is short. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {w : Batch} {a b l m r x v q : ℝ} {P Q : Bins} {f g : ℝ → ℝ} {n : ℕ}

theorem sq_expand (hf : Continuous f) (l r h : ℝ) :
    (∫ x in l..r, (f x - h)^2) =
      (∫ x in l..r, f x ^ 2) - 2*h*(prim f r - prim f l) + (r-l)*h^2 := by
  have h1 : IntervalIntegrable (fun x => f x ^ 2) volume l r := (hf.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => 2*h*f x) volume l r :=
    (hf.const_mul _).intervalIntegrable _ _
  rw [prim_sub hf, ← intervalIntegral.integral_const_mul, ← smul_eq_mul (r-l),
    ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub h1 h2,
    ← intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const]
  congr 1; ext x; ring

/-- The mean is the best constant. -/
theorem sq_center (hf : Continuous f) (hlr : l < r) (h : ℝ) :
    (∫ x in l..r, (f x - h)^2) = (∫ x in l..r, (f x - (prim f r - prim f l)/(r-l))^2) +
      (r-l)*((prim f r - prim f l)/(r-l) - h)^2 := by
  have := (sub_pos.mpr hlr).ne'
  rw [sq_expand hf, sq_expand hf]
  field_simp
  ring

theorem freeCost_nonneg (f : ℝ → ℝ) (n : ℕ) (h : l ≤ r) : 0 ≤ freeCost f n l r :=
  mul_nonneg n.cast_nonneg (intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _)

theorem freeCost_self (f : ℝ → ℝ) (n : ℕ) (l : ℝ) : freeCost f n l l = 0 := by simp [freeCost]

theorem binCost_nonneg (f : ℝ → ℝ) (n : ℕ) (w : Batch) (h : l ≤ r) : 0 ≤ binCost f n w (l,r) :=
  mul_nonneg n.cast_nonneg (intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _)

theorem sq_int_nonneg (hlr : l ≤ r) (h : ℝ) : 0 ≤ ∫ x in l..r, (f x - h)^2 :=
  intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _

/-- A free cell costs at most any constant fit on a larger interval. -/
theorem freeCost_le_const (hf : Continuous f) (n : ℕ) (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b)
    (h : ℝ) : freeCost f n l r ≤ n * ∫ x in a..b, (f x - h)^2 := by
  refine mul_le_mul_of_nonneg_left ?_ n.cast_nonneg
  have hi (u v : ℝ) : IntervalIntegrable (fun x => (f x - h)^2) volume u v :=
    ((hf.sub continuous_const).pow 2).intervalIntegrable _ _
  rcases hlr.eq_or_lt with rfl | hlt
  · simpa using sq_int_nonneg (hal.trans hrb) h
  have h1 := sq_center hf hlt h
  have h2 : 0 ≤ (r-l)*((prim f r - prim f l)/(r-l) - h)^2 := by
    have := sub_pos.mpr hlt; positivity
  have h3 := sq_int_nonneg (f := f) hal h
  have h4 := sq_int_nonneg (f := f) hrb h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a l) (hi l b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi l r) (hi r b)]
  linarith

theorem freeCost_mono (hf : Continuous f) (n : ℕ) (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b) :
    freeCost f n l r ≤ freeCost f n a b := freeCost_le_const hf n hal hlr hrb _

theorem freeCost_le_bin (hf : Continuous f) (n : ℕ) (w : Batch) (hal : a ≤ l) (hlr : l ≤ r)
    (hrb : r ≤ b) : freeCost f n l r ≤ binCost f n w (a,b) := freeCost_le_const hf n hal hlr hrb _

/-- The cost of a bin is the cost of the free cell plus the error of the count. -/
theorem binCost_eq (hf : Continuous f) (hn : 0 < n) (w : Batch) (hlr : l < r) :
    binCost f n w (l,r) = freeCost f n l r +
      ((cnt w l r : ℝ) - n * (prim f r - prim f l))^2 / (n*(r-l)) := by
  have h1 := (sub_pos.mpr hlr).ne'
  have h2 : (n:ℝ) ≠ 0 := by positivity
  simp only [binCost, freeCost]
  rw [sq_center hf hlr, mul_add, add_right_inj]
  field_simp
  ring

/-- **(4.2)** On the regular event a bin that is not too short costs little more than a free
cell. -/
theorem binCost_le (hf : Continuous f) (hn : 0 < n) (hv : 0 < v) (hR : RegAt f n v q w)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : v ≤ r - l) :
    binCost f n w (l,r) ≤ freeCost f n l r + q := by
  have hlr' : l < r := by linarith
  rw [binCost_eq hf hn w hlr']
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 := sub_pos.mpr hlr'
  rw [add_le_add_iff_left, div_le_iff₀ (by positivity)]
  exact hR l r hl hr hlr

theorem RegAt.nonneg (hn : 0 < n) (hv : v ≤ 1) (hR : RegAt f n v q w) : 0 ≤ q := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have := (sq_nonneg _).trans (hR 0 1 le_rfl le_rfl (by linarith))
  rw [sub_zero, mul_one] at this
  exact nonneg_of_mul_nonneg_left this h1

/-- Short cells cost little. -/
theorem freeCost_le (h : Dens f g) (n : ℕ) (hlr : l ≤ r) :
    freeCost f n l r ≤ n * ((r-l)^2 * ∫ x in l..r, g x ^ 2) := by
  rcases hlr.eq_or_lt with rfl | hlt
  · simp [freeCost_self]
  refine (freeCost_le_const h.cont n le_rfl hlr le_rfl (f l)).trans
    (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg)
  have h1 : (∫ x in l..r, (f x - f l)^2) ≤ ∫ _ in l..r, (r-l) * ∫ x in l..r, g x ^ 2 := by
    apply intervalIntegral.integral_mono_on hlr
      (((h.cont.sub continuous_const).pow 2).intervalIntegrable _ _) intervalIntegrable_const
    intro x hx
    change (f x - f l)^2 ≤ _
    rcases hx.1.eq_or_lt with rfl | hlt'
    · rw [sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (sub_nonneg.mpr hlr)
        (intervalIntegral.integral_nonneg_of_forall hlr fun x => sq_nonneg (g x))
    rw [h.ftc]
    refine (integral_cauchy hlt' (h.int _ _) (h.sq _ _)).trans ?_
    have h2 : (∫ x in l..x, g x ^ 2) ≤ ∫ x in l..r, g x ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (h.sq _ _)
    exact mul_le_mul (by linarith [hx.2]) h2
      (intervalIntegral.integral_nonneg_of_forall hx.1 fun _ => sq_nonneg _)
      (sub_nonneg.mpr hlr)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  refine h1.trans_eq (by ring)

/-- The cost of a partition of [0,1] is n times its loss. -/
theorem cost_eq (hf : Continuous f) (hn : 0 < n) (X : Fin n → ℝ) {B : Bins}
    (hB : FreePartition B) : ∑ e ∈ B, binCost f n (draw n X) e = n * histLoss f X B := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [hB.histLoss_cont X hf, lossOf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [binCost, binLossOf, cnt_draw, mul_div_mul_left _ _ hn']; rfl

end OracleCount.AlmostSure
