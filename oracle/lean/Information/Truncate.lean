module

public import Information.Threshold

@[expose] public section
open MeasureTheory
namespace OracleCount.Information
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A uniformly bounded kurtosis suffices, even if the untruncated variance diverges. -/
theorem truncate_lower {V : Ω → ℝ} {d v M b : ℝ}
    (h2 : Integrable (fun x => V x ^ 2) μ) (h4 : Integrable (fun x => V x ^ 4) μ)
    (he : (∫ x, V x ^ 2 ∂μ) = v) (he4 : (∫ x, V x ^ 4 ∂μ) ≤ 7*v^2)
    (hd : 0 ≤ d) (hb : 0 < b) (hl : b ≤ d+v) (hM : 0 < M) :
    b - 7*b^2 / M ≤ ∫ x, min (d + V x ^ 2) M ∂μ := by
  let k := b/(d+v)
  have hp := hb.trans_le hl
  have hk : 0 ≤ k := div_nonneg hb.le hp.le
  have hk1 : k ≤ 1 := (div_le_one hp).mpr hl
  have hv : 0 ≤ v := he ▸ integral_nonneg fun x => sq_nonneg (V x)
  have hkb : k * (d+v) = b := div_mul_cancel₀ b hp.ne'
  let W := fun x => d + V x ^ 2
  have hi : Integrable W μ := (integrable_const _).add h2
  have hi2 : Integrable (fun x => W x ^ 2) μ := by
    convert ((integrable_const (d^2)).add (h2.const_mul (2*d))).add h4 using 1
    ext x; simp [W]; ring
  have hw : (∫ x, W x ∂μ) = d + v := by
    rw [show W = fun x => d + V x ^ 2 from rfl, integral_add (integrable_const _) h2, he]
    simp
  have hw2 : (∫ x, W x ^ 2 ∂μ) ≤ 7*(d+v)^2 := by
    simp_rw [show ∀ x, W x ^ 2 = d^2 + (2*d)*(V x ^ 2) + V x ^ 4 by intro x; unfold W; ring]
    have hi3 : Integrable (fun x => d^2 + 2*d*V x^2) μ := (integrable_const _).add (h2.const_mul _)
    rw [integral_add hi3 h4,
      integral_add (integrable_const _) (h2.const_mul _), integral_const_mul, he]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith
  let c := k^2/M
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ = k*(d+v) - c*(7*(d+v)^2) := by
      unfold c
      rw [← hkb]
      ring
    _ ≤ ∫ x, k * W x - c * W x ^ 2 ∂μ := by
      rw [integral_sub (hi.const_mul _) (hi2.const_mul _), integral_const_mul,
        integral_const_mul, hw]
      exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hw2 hc)
    _ ≤ _ := by
      apply integral_mono ((hi.const_mul _).sub (hi2.const_mul _)) (show Integrable (fun x => min (W x) M) μ from
        Integrable.of_mem_Icc 0 M (hi.aemeasurable.min aemeasurable_const)
          (Filter.Eventually.of_forall (fun x => ⟨le_min (add_nonneg hd (sq_nonneg _)) hM.le,min_le_right _ _⟩)))
      intro x
      change k*W x - c*W x ^ 2 ≤ min (W x) M
      have hn : 0 ≤ W x := add_nonneg hd (sq_nonneg _)
      refine le_min (le_trans (sub_le_self _ (by positivity)) (mul_le_of_le_one_left hn hk1)) ?_
      unfold c
      field_simp
      nlinarith [sq_nonneg (M-k*W x), mul_nonneg (mul_nonneg hk hn) hM.le]
end OracleCount.Information
