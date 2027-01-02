module

public import PseudoRegular.SixMerge
import PriceLimit.Walk
import Mathlib.Tactic

/-! # Polynomial tail for the largest displacement in a grid window

The walk maximum estimate in PriceLimit is uniform over translated windows.
Taking the fortieth power gives a summable error after covering both the
start and the step of the progression.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk SharpCount.Mesh PriceLimit

private theorem max_power {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (k.factorial : ℝ) * (x⁻¹)^k := by
  rw [Real.exp_neg,inv_pow,← div_eq_mul_inv,← inv_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (Real.pow_div_factorial_le_exp x hx.le k)

/-- The maximal fluctuation of any fixed window of L Gaussian increments. -/
theorem rare_max : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i L : ℕ) (r : ℝ), 0 < r →
    gaussLaw.real {g | ∃ j : ℕ, i ≤ j ∧ j ≤ i+L ∧ r < |∑ l ∈ Finset.Ico i j, g l|} ≤
      C * ((L:ℝ)/r^2)^40 := by
  refine ⟨2 * (Nat.factorial 40 : ℝ) * 2^40, by positivity, fun i L r hr => ?_⟩
  rcases L.eq_zero_or_pos with rfl|hL
  · have he : {g : ℕ → ℝ | ∃ j : ℕ, i ≤ j ∧ j ≤ i+0 ∧ r < |∑ l ∈ Finset.Ico i j, g l|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro g ⟨j,hij,hji,h⟩
      obtain rfl : i = j := by omega
      simp [hr.not_gt] at h
    rw [he,measureReal_empty]
    positivity
  let A := {g : ℕ → ℝ | ∃ k ≤ L, r < |path 1 g k|}
  have hm : MeasurableSet A := by
    have ha : A = ⋃ k, ⋃ _ : k ≤ L, {g | r < |path 1 g k|} := by ext g; simp [A]
    rw [ha]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (path_measurable 1 k))
  have hshift : MeasurePreserving (shft i) gaussLaw gaussLaw :=
    ⟨by unfold shft; fun_prop, gaussLaw_shift i⟩
  refine le_trans (measureReal_mono ?_) ((hshift.measureReal_preimage hm.nullMeasurableSet).le.trans ?_)
  · rintro g ⟨j,hij,hj,h⟩
    refine ⟨j-i,by omega,?_⟩
    rw [Finset.sum_Ico_eq_sum_range] at h
    simpa only [path,Real.sqrt_one,one_mul,shft] using h
  refine (path_max one_pos hL hr.le).trans ?_
  rw [mul_one,neg_div]
  refine (mul_le_mul_of_nonneg_left (max_power (show 0 < r^2/(2*(L:ℝ)) by positivity) 40)
    zero_le_two).trans_eq ?_
  rw [inv_div,mul_div_assoc,mul_pow]
  ring

end OracleCount.PseudoRegular
