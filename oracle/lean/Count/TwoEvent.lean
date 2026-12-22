module

public import Count.UniformTime
public import Count.Mixture

/-! A positive-probability event for two close, ordered observations. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

theorem two_sample_measurable :
    MeasurableSet {X : Fin 2 → ℝ | 700/1000 < X 0 ∧ X 0 < X 1 ∧ X 1 < 705/1000} :=
  (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    ((measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)).inter
      (measurableSet_lt (measurable_pi_apply 1) measurable_const))

private theorem interval_positive {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < linearLaw (Ioc a b) := by
  have hm := strictMonoOn_cdf.mono (Icc_subset_Icc ha hb)
  rw [linearLaw, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hb),
    lintegral_deriv_eq_volume_image_of_monotoneOn measurableSet_Ioc
      (fun x _ => (hasDerivAt_cdf x).hasDerivWithinAt) (hm.monotoneOn.mono Ioc_subset_Icc_self),
    ContinuousOn.image_Ioc_of_strictMonoOn hab.le continuous_cdf.continuousOn hm,
    Real.volume_Ioc, ENNReal.ofReal_pos, sub_pos]
  exact hm ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab

theorem two_sample_positive :
    0 < (iidLaw linearLaw 2).real {X | 700/1000 < X 0 ∧ X 0 < X 1 ∧ X 1 < 705/1000} := by
  let S (i : Fin 2) := if i = 0 then Ioc (700/1000:ℝ) (702/1000) else Ioc (702/1000) (704/1000)
  have hs : univ.pi S ⊆ {X : Fin 2 → ℝ | 700/1000 < X 0 ∧ X 0 < X 1 ∧ X 1 < 705/1000} := by
    intro X hX
    have h₀ : X 0 ∈ Ioc (700/1000:ℝ) (702/1000) := by simpa [S] using hX 0 (mem_univ _)
    have h₁ : X 1 ∈ Ioc (702/1000:ℝ) (704/1000) := by simpa [S] using hX 1 (mem_univ _)
    exact ⟨h₀.1,h₀.2.trans_lt h₁.1,h₁.2.trans_lt (by norm_num)⟩
  refine lt_of_lt_of_le ?_ (measureReal_mono hs)
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨?_,measure_lt_top _ _⟩
  rw [iidLaw,Measure.pi_pi,Fin.prod_univ_two]
  have h₀ : 0 < linearLaw (Ioc (700/1000:ℝ) (702/1000)) :=
    interval_positive (by norm_num) (by norm_num) (by norm_num)
  have h₁ : 0 < linearLaw (Ioc (702/1000:ℝ) (704/1000)) :=
    interval_positive (by norm_num) (by norm_num) (by norm_num)
  simpa [S] using (pos_iff_ne_zero.mpr (mul_ne_zero h₀.ne' h₁.ne'))

end OracleCount
