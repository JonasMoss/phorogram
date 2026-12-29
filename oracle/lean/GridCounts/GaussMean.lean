module
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # From event probabilities to means

For oracle/notes/ratio-one-general.md, §5, Step 2, (5.2)–(5.3).
Integrate the event bound up to a threshold M. A second moment bound
controls the contribution above M under either law.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {α : Type*} [MeasurableSpace α] {P Q : Measure α}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {H : α → ℝ} {ε B M : ℝ}

private theorem mean_tail (hm : Measurable H) (hp : Integrable (fun x => H x ^ 2) P)
    (bp : ∫ x, H x ^ 2 ∂P ≤ B) (hM : 0 < M) :
    (∫ x, H x ∂P) - (∫ x, min (H x) M ∂P) ∈ Icc 0 (B / M) := by
  have hi := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hp).integrable
    (by norm_num)
  have ht : Integrable (fun x => min (H x) M) P := hi.inf (integrable_const M)
  refine ⟨sub_nonneg.mpr (integral_mono ht hi (fun x => min_le_left _ _)),?_⟩
  rw [← integral_sub hi ht]
  refine (integral_mono (hi.sub ht) (hp.div_const M) ?_).trans ?_
  · intro x
    change H x - min (H x) M ≤ H x ^ 2 / M
    rcases le_total (H x) M with h | h
    · rw [min_eq_left h,sub_self]
      positivity
    rw [min_eq_right h,le_div_iff₀ hM]
    nlinarith [sq_nonneg (H x - M)]
  · rw [integral_div]
    exact div_le_div_of_nonneg_right bp hM.le

private theorem mean_bounded (htv : ∀ E, MeasurableSet E → |P.real E - Q.real E| ≤ ε)
    (hm : Measurable H) (hn : ∀ x, 0 ≤ H x) (hb : ∀ x, H x ≤ M) (hM : 0 < M) :
    |(∫ x, H x ∂P) - ∫ x, H x ∂Q| ≤ M * ε := by
  have he (μ : Measure α) [IsProbabilityMeasure μ] :
      (∫ x, H x ∂μ) = ∫ t in Ioc 0 M, μ.real {x | t ≤ H x} := by
    have hi : Integrable H μ := (integrable_const M).mono' hm.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]; exact hb x)
    exact hi.integral_eq_integral_Ioc_meas_le (.of_forall hn) (.of_forall hb)
  have ht (μ : Measure α) [IsProbabilityMeasure μ] :
      IntegrableOn (fun t => μ.real {x | t ≤ H x}) (Ioc 0 M) := by
    have hd : Antitone (fun t => μ.real {x | t ≤ H x}) :=
      fun _ _ h => measureReal_mono (fun _ hx => h.trans hx)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le).mp hd.intervalIntegrable
  rw [he P,he Q,← integral_sub (ht P) (ht Q),← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε) (by finiteness) ?_).trans_eq ?_
  · intro t _
    rw [Real.norm_eq_abs]
    exact htv _ (measurableSet_le measurable_const hm)
  rw [Real.volume_real_Ioc_of_le hM.le,sub_zero,mul_comm]

/-- Transfer the mean of a nonnegative statistic with bounded second moments.
Only the larger of the two truncation errors enters the bound. -/
theorem gauss_mean (htv : ∀ E, MeasurableSet E → |P.real E - Q.real E| ≤ ε)
    (hm : Measurable H) (hn : ∀ x, 0 ≤ H x)
    (hp : Integrable (fun x => H x ^ 2) P) (hq : Integrable (fun x => H x ^ 2) Q)
    (bp : ∫ x, H x ^ 2 ∂P ≤ B) (bq : ∫ x, H x ^ 2 ∂Q ≤ B) (hM : 0 < M) :
    |(∫ x, H x ∂P) - ∫ x, H x ∂Q| ≤ M * ε + B / M := by
  obtain ⟨hp₀,hp₁⟩ := mean_tail hm hp bp hM
  obtain ⟨hq₀,hq₁⟩ := mean_tail hm hq bq hM
  have h := mean_bounded htv (hm.min measurable_const)
    (fun x => le_min (hn x) hM.le) (fun x => min_le_right _ _) hM
  rw [abs_le] at h ⊢
  constructor <;> linarith

end OracleCount.GridCone
