module

public import H1Counts.Order
public import H1Counts.Upper

/-! The order of both extreme optimal counts for H¹ densities on [0,1]. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ}

/-- **Order n^{2/3} for every nonuniform H¹[0,1] density.** Here `loCount f X`
and `hiCount f X` are the least and greatest numbers of occupied bins among
fits whose loss tends to the infimum at fixed sample X. -/
theorem h1_count_order (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      (∀ᶠ n : ℕ in atTop,
        c*(n:ℝ)^(2/3:ℝ) ≤ ∫ X, loCount f X ∂iidLaw (densLaw f) n ∧
        (∫ X, loCount f X ∂iidLaw (densLaw f) n) ≤ ∫ X, hiCount f X ∂iidLaw (densLaw f) n ∧
        (∫ X, hiCount f X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(2/3:ℝ)) ∧
      Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real
        {X | c*(n:ℝ)^(2/3:ℝ) ≤ loCount f X}) atTop (𝓝 1) := by
  have hp := h.prob
  obtain ⟨a, ha, h1⟩ := h1_lower_probability h hne
  obtain ⟨b, hb, h2⟩ := h1_lower_expectation h hne
  obtain ⟨C, hC, h3⟩ := h1_upper h
  refine ⟨min a b, max C (min a b), lt_min ha hb, le_max_right _ _, ?_, ?_⟩
  · filter_upwards [h2] with n hn
    refine ⟨le_trans (by gcongr; exact min_le_right _ _) hn, ?_,
      (h3 n).trans (by gcongr; exact le_max_left _ _)⟩
    exact integral_mono (h.counts_integrable n).1 (h.counts_integrable n).2
      fun X => (counts_range f X).2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
      fun n => measureReal_le_one
    refine measureReal_mono fun X hX => ?_
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left a b) (by positivity)) hX

/-- Continuously differentiable densities are included. -/
theorem h1_of_contDiff (h : ContDiff ℝ 1 f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (h1 : (∫ x in (0:ℝ)..1, f x) = 1) : H1Density f :=
  ⟨h.contDiffOn.absolutelyContinuousOnInterval,
    ((h.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _, h0, h1⟩

end OracleCount
