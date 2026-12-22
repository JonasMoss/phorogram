module

public import Count.Rounding

/-! Measurability of a rounded path on the unit interval and integrability
of every bounded measurable state rule evaluated against this path. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Dyadic

variable {u v Z g : ℝ → ℝ} {j : ℕ}

theorem Rounded.measurable_Ico (hv : Rounded u j v) (hu : HasEnergyOn u 0 1 1) :
    Measurable ((Ico (0:ℝ) 1).indicator v) := by
  let f (c : ℕ × ℕ) := (Ico (left c.1 c.2) (right c.1 c.2)).indicator
    (fun _ => v (left c.1 c.2))
  have he : (Ico (0:ℝ) 1).indicator v = fun t => ∑ c ∈ partition u j, f c t := by
    funext t
    by_cases ht : t ∈ Ico (0:ℝ) 1
    · obtain ⟨d,k,h,hx⟩ := exists_leaf hu j ht
      obtain ⟨z,hz⟩ := hv.code h
      rw [indicator_of_mem ht, Finset.sum_eq_single_of_mem _ ((mem_partition hu).mpr h)]
      · unfold f
        rw [indicator_of_mem hx, hz t hx, hz _ ⟨le_rfl, left_lt_right _ _⟩]
      · rintro ⟨e,i⟩ hc hne
        apply indicator_of_notMem
        intro hy
        rcases ((mem_partition hu).mp hc).disjoint h hne with hs | hs
        · exact hy.2.not_ge (hs.trans hx.1)
        · exact hx.2.not_ge (hs.trans hy.1)
    · rw [indicator_of_notMem ht]
      symm
      apply Finset.sum_eq_zero
      rintro ⟨d,k⟩ hc
      have hh := (mem_partition hu).mp hc
      exact indicator_of_notMem (fun hx =>
        ht (Ico_subset_Ico (left_nonneg _ _) (right_le hh.valid) hx)) _
  rw [he]
  exact Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

theorem Rounded.measurable_Icc (hv : Rounded u j v) (hu : HasEnergyOn u 0 1 1) :
    Measurable ((Icc (0:ℝ) 1).indicator v) := by
  classical
  have he : (Icc (0:ℝ) 1).indicator v =
      fun t => if t = 1 then v 1 else (Ico (0:ℝ) 1).indicator v t := by
    funext t
    by_cases ht : t = 1
    · simp [ht]
    · have hm : t ∈ Icc (0:ℝ) 1 ↔ t ∈ Ico (0:ℝ) 1 :=
        and_congr_right' (le_iff_lt_or_eq.trans (or_iff_left ht))
      simp [ht, indicator, hm]
  rw [he]
  exact Measurable.ite (measurableSet_singleton 1) measurable_const (hv.measurable_Ico hu)

theorem Rounded.rule_integrable (hv : Rounded u j v) (hu : HasEnergyOn u 0 1 1)
    (hg : Measurable g) (hb : ∀ x, g x ∈ Icc (0:ℝ) 1) (hZ : Measurable Z) :
    IntervalIntegrable (fun t => g (Z t - v t)) volume 0 1 := by
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun
  · apply (hg.comp (hZ.sub (hv.measurable_Icc hu))).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    simp only [Function.comp_apply, Pi.sub_apply, indicator_of_mem (Ioc_subset_Icc_self ht)]
  · refine Filter.Eventually.of_forall fun t => ?_
    change ‖g (Z t - v t)‖ ≤ ‖(1:ℝ)‖
    rw [norm_one, Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact (hb _).2

end OracleCount.Dyadic

