module
public import Penalised.GlueExpected
import Mathlib.Tactic

/-! Cover the boundary and zero set by an open set of arbitrarily small integral. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

theorem edge_small {f G : ℝ → ℝ} (hf : H1Density f) (hi : IntervalIntegrable G volume 0 1)
    (hz : ∀ x ∈ Ioo (0:ℝ) 1, f x = 0 → G x = 0) {ε : ℝ} (he : 0<ε) :
    ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ Icc (0:ℝ) 1 ⊆ U ∪ V ∧
      (∀ x ∈ U, 0<x ∧ x<1 ∧ 0<f x) ∧ (∫ x in (0:ℝ)..1, V.indicator G x) < ε := by
  let r := fun x : ℝ => min (min x (1-x)) (ext f x)
  have hr : Continuous r :=
    (continuous_id.min (continuous_const.sub continuous_id)).min hf.dens.cont
  let V := fun n : ℕ => {x | r x < 1 / ((n:ℝ)+1)}
  have hopen (n : ℕ) : IsOpen (V n) := isOpen_lt hr continuous_const
  have ht : Tendsto (fun n => ∫ x in Ioc (0:ℝ) 1, (V n).indicator G x) atTop
      (𝓝 (∫ _ in Ioc (0:ℝ) 1, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖G x‖) _ _ hi.1.norm
    · have hmem : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), x ∈ Ioo (0:ℝ) 1 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [hmem] with x hx
      apply tendsto_const_nhds.congr'
      rcases (hf.nonneg x (Ioo_subset_Icc_self hx)).eq_or_lt with h|h
      · filter_upwards with n
        simp [Set.indicator,hz x hx h.symm]
      have hpos : 0 < r x := by
        unfold r
        rw [ext_eq (Ioo_subset_Icc_self hx)]
        exact lt_min (lt_min hx.1 (sub_pos.mpr hx.2)) h
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hpos] with n hn
      exact (Set.indicator_of_notMem (show x ∉ V n from hn.not_gt) G).symm
    · filter_upwards with n
      exact hi.1.aestronglyMeasurable.indicator (hopen n).measurableSet
    · filter_upwards with n
      filter_upwards with x
      exact norm_indicator_le_norm_self _ _
  simp only [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const he).exists
  refine ⟨{x | 0 < r x}, V n, isOpen_lt continuous_const hr,hopen n,?_,?_,?_⟩
  · intro x _
    rcases lt_or_ge 0 (r x) with h|h
    · exact Or.inl h
    exact Or.inr (h.trans_lt (by positivity : (0:ℝ) < 1/((n:ℝ)+1)))
  · intro x hx
    obtain ⟨h,h'⟩ := lt_min_iff.mp (show 0 < r x from hx)
    obtain ⟨hl,hu⟩ := lt_min_iff.mp h
    have ht' := sub_pos.mp hu
    rw [ext_eq ⟨hl.le,ht'.le⟩] at h'
    exact ⟨hl,ht',h'⟩
  · rw [intervalIntegral.integral_of_le zero_le_one]
    exact hn

end OracleCount.Penalised
