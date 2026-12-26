module

public import RegularSecond.Spline.Av

/-! # The error of a bin average against a primitive

With $\mathsf{s}(t)=\frac12\{t\}(1-\{t\})$ and functions with slopes v and w,
$\langle f-f_m,e-e_m\rangle=h^2\int vw\,\mathsf s(mt)dt$ up to $2h^2\|v-v_m\|\|w\|$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {u v w e f : ℝ → ℝ} {m j : ℕ}

def saw (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

/-- The same with mean 0. -/
def wav (t : ℝ) : ℝ := saw t - 1 / 12

theorem saw_mem (t : ℝ) : saw t ∈ Icc (0:ℝ) (1 / 8) := by
  have h1 := Int.fract_nonneg t
  have h2 := (Int.fract_lt_one t).le
  unfold saw
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (Int.fract t - 1 / 2)]

theorem saw_abs (t : ℝ) : |saw t| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [(saw_mem t).1], (saw_mem t).2⟩

theorem wav_abs (t : ℝ) : |wav t| ≤ 1 := by
  have h := saw_mem t
  rw [abs_le]; unfold wav; constructor <;> linarith [h.1, h.2]

theorem measurable_saw : Measurable saw := by unfold saw; fun_prop
theorem measurable_wav : Measurable wav := measurable_saw.sub_const _

theorem wav_periodic : Function.Periodic wav 1 := fun t => by simp [wav, saw]

theorem wav_ii (a b : ℝ) : IntervalIntegrable wav volume a b :=
  intervalIntegrable_const (c := (1:ℝ)) |>.mono_fun measurable_wav.aestronglyMeasurable
    (.of_forall fun t => by simpa [Real.norm_eq_abs] using wav_abs t)

theorem wav_mean : ∫ t in (0:ℝ)..1, wav t = 0 := by
  have h : ∫ t in (0:ℝ)..1, wav t = ∫ t in (0:ℝ)..1, (t / 2 - t ^ 2 / 2 - 1 / 12) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [wav, saw, Int.fract_eq_self.mpr ⟨ht.1.le, ht.2⟩]; ring
  have hd (t : ℝ) : HasDerivAt (fun t => t ^ 2 / 4 - t ^ 3 / 6 - t / 12)
      (t / 2 - t ^ 2 / 2 - 1 / 12) t := by
    have := (((hasDerivAt_pow 2 t).div_const 4).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_sub
      ((hasDerivAt_id' t).div_const 12)
    refine this.congr_deriv ?_
    push_cast; ring
  have hc : Continuous fun t : ℝ => t / 2 - t ^ 2 / 2 - 1 / 12 := by fun_prop
  rw [h, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  norm_num

theorem wav_integral (a b : ℝ) : |∫ t in a..b, wav t| ≤ 1 := by
  set k := ⌊b - a⌋
  have h1 : ∫ t in a..a + k • (1:ℝ), wav t = 0 := by
    rw [wav_periodic.intervalIntegral_add_zsmul_eq k a (fun _ _ => wav_ii _ _),
      wav_periodic.intervalIntegral_add_eq a 0, zero_add, wav_mean, smul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (wav_ii a (a + k • (1:ℝ))) (wav_ii _ b), h1,
    zero_add, ← Real.norm_eq_abs]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a + k • (1:ℝ)) (b := b)
    (f := wav) (C := 1) fun t _ => by rw [Real.norm_eq_abs]; exact wav_abs t
  refine h2.trans ?_
  have h3 := Int.floor_le (b - a)
  have h4 := Int.lt_floor_add_one (b - a)
  rw [zsmul_eq_mul, mul_one, one_mul, abs_le]
  constructor <;> linarith

/-- The oscillating factor has small integrals over intervals. -/
theorem wav_interval (hm : 0 < m) (a b : ℝ) :
    |∫ t in a..b, wav (m * t)| ≤ 1 / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left wav hm'.ne', smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hm'), ← one_div]
  exact mul_le_of_le_one_right (by positivity) (wav_integral _ _)

/-- Integration by parts in one bin. -/
theorem cell_saw (hm : 0 < m) (hj : j < m) (hp : Prim e w) (hw : MemLp w 2 unitVol) :
    ∫ x in ucell m j, (x - ((j:ℝ) + 1 / 2) / m) * e x =
      1 / m ^ 2 * ∫ x in ucell m j, w x * saw (m * x) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set α := (j:ℝ) / m with hα
  set β := ((j:ℝ) + 1) / m with hβ
  have hαβ : α ≤ β := by simp only [hα, hβ]; gcongr; linarith
  have hα0 : 0 ≤ α := by positivity
  have hβ1 : β ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast hj)
  let q : ℝ → ℝ := fun x => (x - α) * (β - x) / 2
  let E : ℝ → ℝ := fun x => e 0 + ∫ t in (0:ℝ)..x, w t
  have hi := GeneralPilot.memLp_ii hw
  have hsub : uIcc α β ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hαβ, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hα0 hβ1
  have hE : AbsolutelyContinuousOnInterval E α β := by
    have h1 := (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).mono hsub
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => e 0) α β :=
      (LipschitzWith.const (e 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h2.add h1
  have hdq (x : ℝ) : HasDerivAt q (-(x - ((j:ℝ) + 1 / 2) / m)) x := by
    have := (((hasDerivAt_id' x).sub_const α).fun_mul ((hasDerivAt_id' x).const_sub β)).div_const 2
    refine this.congr_deriv ?_
    simp only [hα, hβ]; field_simp; ring
  have hq : AbsolutelyContinuousOnInterval q α β := by
    have hc : Continuous fun x => -(x - ((j:ℝ) + 1 / 2) / m) := by fun_prop
    have h1 := ((hc.intervalIntegrable α β).absolutelyContinuousOnInterval_intervalIntegral
      (c := α) (by simp))
    have h2 : (fun x => ∫ t in α..x, -(t - ((j:ℝ) + 1 / 2) / m)) = q := by
      ext x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdq t) (hc.intervalIntegrable _ _)]
      simp [q]
    rwa [h2] at h1
  have key := hq.integral_mul_deriv_eq_deriv_mul hE
  have hq0 : q α = 0 ∧ q β = 0 := by simp [q]
  rw [hq0.1, hq0.2, zero_mul, zero_mul, sub_zero, zero_sub] at key
  have e1 : ∫ x in α..β, deriv q x * E x = -∫ x in ucell m j, (x - ((j:ℝ) + 1 / 2) / m) * e x := by
    rw [intervalIntegral.integral_of_le hαβ, ← ucell_eq, ← integral_neg]
    refine cell_congr fun x hx => ?_
    rw [(hdq x).deriv, hp x (Ioc_subset_Icc_self (ucell_subset hm hj hx))]
    ring
  have e2 : ∫ x in α..β, q x * deriv E x = 1 / m ^ 2 * ∫ x in ucell m j, w x * saw (m * x) := by
    rw [intervalIntegral.integral_of_le hαβ, ← ucell_eq, ← integral_const_mul]
    refine setIntegral_congr_ae (measurableSet_ucell m j) ?_
    have hne : ∀ᵐ x : ℝ, x ≠ β := by simp [ae_iff]
    filter_upwards [hi.ae_hasDerivAt_integral, hne] with x hx hxβ hxc
    obtain ⟨h1, h2⟩ := (mem_ucell m j x).mp hxc
    have h3 := (hx (hsub (by rw [uIcc_of_le hαβ]; exact ⟨h1.le, h2⟩)) 0 (by simp)).const_add (e 0)
    have h4 : (j:ℝ) < m * x := by rw [div_lt_iff₀ hm'] at h1; linarith
    have h5 : (m:ℝ) * x < j + 1 := by
      have := lt_of_le_of_ne h2 hxβ
      rw [lt_div_iff₀ hm'] at this; linarith
    have h6 : Int.fract ((m:ℝ) * x) = m * x - j := by
      rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, j, by push_cast; ring⟩
    rw [h3.deriv, saw, h6]
    simp only [q, hα, hβ]; field_simp; ring
  rw [e1, e2] at key
  linarith

end OracleCount.RegularSecond.Spline
