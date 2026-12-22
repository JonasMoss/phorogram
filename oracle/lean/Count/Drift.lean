module

public import Count.Bridge

/-! The physical path after a jump drifts until the next jump or knot.
The starting state here is the right limit. The drift integrals ignore
both endpoints, while the approximation must hold on the closed interval. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {u v Z : ℝ → ℝ} {a ε b s t : ℝ}

/-- The old rounded value still approximates the continuous curve at the
right endpoint, even if the next cell uses a different rounded value. -/
theorem drift_endpoint (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hu : HasEnergyOn u 0 1 1) (hv : ∀ x ∈ Ico s t, v x = v s)
    (ha : ∀ x ∈ Icc (0:ℝ) 1, |u x - v x| ≤ a) :
    ∀ x ∈ Icc s t, |u x - v s| ≤ a := by
  have hc : IsClosed {x | x ∈ Icc (0:ℝ) 1 ∧ |u x - v s| ≤ a} :=
    isClosed_Icc.isClosed_le (hu.continuousOn.sub continuousOn_const).abs continuousOn_const
  have hsub : Ico s t ⊆ {x | x ∈ Icc (0:ℝ) 1 ∧ |u x - v s| ≤ a} := by
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hs.trans hx.1, hx.2.le.trans ht⟩
    exact ⟨hx', by rw [← hv x hx]; exact ha x hx'⟩
  intro x hx
  rw [← closure_Ico hst.ne] at hx
  exact (closure_minimal hsub hc hx).2

private theorem drift_translate {f g : ℝ → ℝ} (hst : s < t)
    (h : ∀ x ∈ Ioo s t, f (x-s) = g x) :
    (∫ x in (0:ℝ)..(t-s), f x) = ∫ x in s..t, g x := by
  have he := intervalIntegral.integral_comp_sub_right (a := s) (b := t) f s
  rw [sub_self] at he
  rw [← he]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hst.le]
  exact fun x hx => h x hx

theorem drift_realization (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hu : HasEnergyOn u 0 1 1) (hv : ∀ x ∈ Ico s t, v x = v s)
    (ha : ∀ x ∈ Icc (0:ℝ) 1, |u x - v x| ≤ a)
    (hZ : ∀ x ∈ Ioc s t, Z x = b - (x-s)/ε) :
    ∃ z : ℝ → ℝ, Tube.close a ε (b-v s) z (.drift (t-s) (sub_nonneg.mpr hst.le)) ∧
      Tube.mass a ε z (.drift (t-s) (sub_nonneg.mpr hst.le)) =
        (∫ x in s..t, if |Z x-u x| ≤ a then (1:ℝ) else 0) ∧
      Tube.comp a ε (b-v s) (.drift (t-s) (sub_nonneg.mpr hst.le)) =
        -(∫ x in s..t, Tube.test a ε (Z x-v x))/ε := by
  let clamp : ℝ → ℝ := fun x => max 0 (min x 1)
  have hc : Continuous (fun x => u (clamp x)) :=
    hu.continuousOn.comp_continuous (by unfold clamp; fun_prop)
      (fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
  have he (x) (hx : x ∈ Icc s t) : clamp x = x :=
    (congrArg (max 0) (min_eq_left (hx.2.trans ht))).trans (max_eq_right (hs.trans hx.1))
  let z := fun r : ℝ => b - r/ε - u (clamp (s+r))
  refine ⟨z, ?_, ?_, ?_⟩
  · refine ⟨((continuous_const.sub (continuous_id'.div_const ε)).sub
      (hc.comp (continuous_const.add continuous_id'))).measurable, ?_⟩
    intro r hr
    have hx : s+r ∈ Icc s t := ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩
    unfold z
    rw [he _ hx, show b - v s - r/ε - (b-r/ε-u (s+r)) = u (s+r) - v s by ring]
    exact drift_endpoint hs hst ht hu hv ha _ hx
  · unfold Tube.mass
    apply drift_translate hst
    intro x hx
    unfold z
    rw [add_sub_cancel, he x (Ioo_subset_Icc_self hx), hZ x (Ioo_subset_Ioc_self hx)]
  · rw [Tube.comp, intervalIntegral.integral_mul_const]
    have heq : (∫ r in (0:ℝ)..(t-s), Tube.test a ε (b - v s - r/ε)) =
        ∫ x in s..t, Tube.test a ε (Z x - v x) := by
      apply drift_translate hst
      intro x hx
      rw [hZ x (Ioo_subset_Ioc_self hx), hv x (Ioo_subset_Ico_self hx), sub_right_comm]
    rw [heq]
    ring

end OracleCount
