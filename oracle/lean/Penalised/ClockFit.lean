module
public import Penalised.BlockTransfer
import Mathlib.Tactic

/-! Squared error of the empirical path from count, clock and drift errors. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private theorem sum_sq_three (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  linarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]

theorem observation_error {f : ℝ → ℝ} (hf : H1Density f) {n J : ℕ} {x w θ R S D : ℝ}
    {X : Fin n → ℝ} {P : Path} {b : ℝ → ℝ}
    (hx : 0 ≤ x) (hw : 0 < w) (hr : x+w*J ≤ 1)
    (hY : ∀ t ∈ Icc (0:ℝ) J, |empiricalPath X x w (f x) t -
      (clockIncrement f b x w (f x) t + ∫ z in (0:ℝ)..t, truePath f n x w (f x) z)| ≤ R)
    (hC : ∀ t ∈ Icc (0:ℝ) J, |clockIncrement f b x w (f x) t - P t|^2 ≤ S)
    (hD : ∀ t ∈ Icc (0:ℝ) J, |truePath f n x w (f x) t - θ*t| ≤ D) :
    ∀ t ∈ Icc (0:ℝ) J, |empiricalPath X x w (f x) t - observation P θ t|^2 ≤
      3*(R^2+S+(J:ℝ)^2*D^2) := by
  let F := f x
  have hright (t : ℝ) (ht : t ∈ Icc (0:ℝ) J) : x+w*t ≤ 1 :=
    le_trans (by have := ht.2; gcongr) hr
  have ha : ContinuousOn (truePath f n x w F) (Icc (0:ℝ) J) := by
    apply continuousOn_const.mul
    apply ContinuousOn.sub _ continuousOn_const
    apply hf.ac.continuousOn.comp (show ContinuousOn (fun t => x+w*t) _ by fun_prop)
    intro t ht
    rw [uIcc_of_le zero_le_one]
    exact ⟨by have := ht.1; dsimp; positivity, hright t ht⟩
  intro t ht
  have ht₀ := ht.1
  have h₂ : |(∫ z in (0:ℝ)..t, truePath f n x w F z) - θ*t^2/2| ≤ D*t := by
    have hi : IntervalIntegrable (truePath f n x w F) volume 0 t :=
      (ha.mono (by rw [uIcc_of_le ht₀]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [show θ*t^2/2 = ∫ z in (0:ℝ)..t, θ*z by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring,
      ← intervalIntegral.integral_sub hi ((show Continuous (fun z : ℝ => θ*z) by fun_prop).intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := t) (f := fun z => truePath f n x w F z - θ*z)
      (C := D) (by
        intro z hz
        rw [uIoc_of_le ht₀] at hz
        exact (Real.norm_eq_abs _).trans_le (hD z ⟨hz.1.le,hz.2.trans ht.2⟩))
    simpa [abs_of_nonneg ht₀] using h
  let y := empiricalPath X x w F t
  let u := clockIncrement f b x w F t
  let v := ∫ z in (0:ℝ)..t, truePath f n x w F z
  have hu := pow_le_pow_left₀ (abs_nonneg _) (hY t ht) 2
  have hv := hC t ht
  have hd := (abs_nonneg _).trans (hD t ht)
  have hz := pow_le_pow_left₀ (abs_nonneg _) (h₂.trans
    (mul_le_mul_of_nonneg_left ht.2 hd)) 2
  rw [sq_abs] at hu hv hz ⊢
  rw [mul_pow,mul_comm (D^2)] at hz
  change (y - observation P θ t)^2 ≤ _
  rw [show y - observation P θ t = (y - (u+v)) + (u-P t) + (v-θ*t^2/2) by
    unfold observation; ring]
  exact (sum_sq_three _ _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hu hv) hz) (by norm_num))

end OracleCount.Penalised.Local
