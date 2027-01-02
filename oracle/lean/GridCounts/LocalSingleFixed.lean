module
public import GridCounts.LocalSingle
public import GridCounts.LocalFixed
import Mathlib.Tactic

/-! # A fixed slope and one window

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The one-window
count comparison alone suffices for deterministic slopes, even when
the window touches a boundary of the support.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem fixed_single_bound {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ}
    {A : Set ℝ} (hn : 0 < n) (ha : MeasurableSet A) (s : ℝ) :
    singleGap P n A (fun _ => s) (P.real A) := by
  intro E he
  have := (Measure.isProbabilityMeasure_map_iff (μ := poissonSample P n)
    (measurable_localRecord ha).aemeasurable).mpr inferInstance
  rw [Measure.map_const,measure_univ,one_smul,Measure.prod_dirac,
    map_measureReal_apply measurable_prodMk_right he,
    map_measureReal_apply (measurable_localRecord ha) (he.preimage measurable_prodMk_right)]
  exact local_tv hn ha (he.preimage measurable_prodMk_right)

theorem fixed_single_window {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {R ε : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {x : ℝ} {A : Set ℝ}, MeasurableSet A →
      (∀ t ∈ A, |x-t| ≤ R/cubeTime n) →
      ∀ s : ℝ, singleGap (densLaw f) n A (fun _ => s) ε := by
  obtain ⟨v,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf
  have hp := densLaw_le_volume (f := f) (D := |f v|) fun _ ht =>
    (hmax ht).trans (le_abs_self _)
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hm := (ht.const_div_atTop R).const_mul (2 * |f v|)
  rw [mul_zero] at hm
  filter_upwards [eventually_gt_atTop 0,ht.eventually_gt_atTop 0,
    hm.eventually (gt_mem_nhds he)] with n hn ht' hm'
  intro x A ha hA s E hE
  exact (fixed_single_bound hn ha s E hE).trans
    ((local_window_mass (abs_nonneg _) hp (div_nonneg hR ht'.le) hA).trans hm'.le)

end OracleCount.GridCone
