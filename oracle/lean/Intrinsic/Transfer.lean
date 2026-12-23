module

public import Intrinsic.Sobolev
public import Intrinsic.Blocks
public import Intrinsic.Projector

open MeasureTheory Set Finset
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic

/-- Transfer from cell means to a line. The line need not be optimal.
We center at the left endpoint before applying the subdivision estimate. -/
theorem affine_transfer {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1)))
    (ftc : ∀ l x, 0 ≤ l → l ≤ x → x ≤ 1 → f x - f l = ∫ t in l..x, g t)
    {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r)
    {q : ℕ} (hq : 2 ≤ q) (a b : ℝ) :
    let e := fun i : ℕ => l + i * ((r-l)/q)
    let y := fun i : ℕ => a + b * ((e i + e (i+1))/2)
    (∫ x in l..r, (f x - (a+b*x))^2) ≤
      12 * (∑ i ∈ range q, ∫ x in e i..e (i+1), (f x-y i)^2) +
      12 * ((r-l)/q)^2 * ∫ x in l..r, g x^2 := by
  intro e y
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : (0:ℝ) < q := by linarith
  have he (i : ℕ) : e i < e (i+1) := by
    unfold e; push_cast
    linarith [div_pos (sub_pos.mpr hlr) hpos]
  have heq : e q = r := by unfold e; field_simp; ring
  have he0 : e 0 = l := by simp [e]
  let L := fun x => a+b*x
  let R := ∫ x in l..r, (f x - L x)^2
  let S := ∑ i ∈ range q, ∫ x in e i..e (i+1), (f x-y i)^2
  let D := ∑ i ∈ range q, ∫ x in e i..e (i+1), (L x-y i)^2
  let V := ∫ x in l..r, (a-f l+b*x)^2
  have split : R ≤ 3*S + (3/2)*D := by
    have ht := intervalIntegral.sum_integral_adjacent_intervals (a := e) (n := q)
      (μ := volume) (f := fun x => (f x-L x)^2)
      (fun _ _ => Continuous.intervalIntegrable (by unfold L; fun_prop) _ _)
    rw [he0,heq] at ht
    unfold R S D
    rw [← ht,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by unfold L; fun_prop) _ _)]
    apply intervalIntegral.integral_mono_on (he i).le
      (Continuous.intervalIntegrable (by unfold L; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold L; fun_prop) _ _)
    intro x _
    linarith only [sq_nonneg (2*(f x-y i)+(L x-y i))]
  have disc : D ≤ (1/(q:ℝ))^2 * V := by
    refine le_trans ?_ (affine_subdivision (s := q) (by omega) hlr (a-f l) b)
    apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    change _ = ∫ x in e i..e (i+1), (a-f l+b*x -
      (∫ t in e i..e (i+1), a-f l+b*t)/(e (i+1)-e i))^2
    rw [affine_mean (he i)]
    congr 1
    funext x
    unfold L y
    ring
  have v : V ≤ 2 * ((r-l)^2 * ∫ x in l..r, g x^2) + 2*R := by
    have h := anchored_error hf hg ftc hl hr hlr 0
    simp only [zero_mul, sub_zero] at h
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
    unfold V R L
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_mono_on hlr.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x _
    linarith only [sq_nonneg (2*f x-f l-(a+b*x))]
  have hR : 0 ≤ R := intervalIntegral.integral_nonneg hlr.le fun _ _ => sq_nonneg _
  have hsmall : (1/(q:ℝ))^2 * R ≤ R/4 := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (q:ℝ)^2 - 4 by nlinarith) hR]
  change R ≤ 12*S + _
  rw [div_pow]
  simp only [one_div, inv_pow] at disc hsmall
  simp only [div_eq_mul_inv]
  linarith only [split, disc, hsmall, mul_le_mul_of_nonneg_left v
    (show 0 ≤ ((q:ℝ)^2)⁻¹ by positivity)]

end OracleCount.Intrinsic
