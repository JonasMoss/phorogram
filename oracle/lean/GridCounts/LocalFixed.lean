module
public import GridCounts.LocalGaussian
public import GridCounts.LocalErrorLimit
import Mathlib.Tactic

/-! # The fixed-slope comparison for separated windows

For oracle/notes/ratio-one-general.md, §4, Lemma 4. A deterministic
pair of slopes leaves only the count comparison. The two windows
have vanishing total mass, uniformly in their centers and shapes.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem fixed_local_windows {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {ζ R ε : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hz : 0 < ζ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {x y : ℝ} {A B : Set ℝ},
      SeparatedWindows ζ (R/cubeTime n) x y A B →
      ∀ s : ScorePair, idealGap (densLaw f) n A B (fun _ => s) ε := by
  obtain ⟨v,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf
  have hp := densLaw_le_volume (f := f) (D := |f v|) fun _ ht =>
    (hmax ht).trans (le_abs_self _)
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hr := ht.const_div_atTop R
  have hm := hr.const_mul (4 * |f v|)
  rw [mul_zero] at hm
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 0),
    hr.eventually (gt_mem_nhds (half_pos (half_pos hz))),hm.eventually (gt_mem_nhds he)]
    with n hn ht' hr' hm'
  intro x y A B w s E hE
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun t ha hb => ?_
    have h := abs_sub_le x t y
    rw [abs_sub_comm t y] at h
    linarith [w.apart,w.inA t ha,w.inB t hb]
  have := poissonPair_prob (densLaw f) n w.measA w.measB
  rw [Measure.map_const,measure_univ,one_smul,Measure.prod_dirac,
    map_measureReal_apply measurable_prodMk_right hE]
  refine (local_fixed_slopes (densLaw f) hn w.measA w.measB hd s hE).trans ?_
  have hr0 := div_nonneg hR ht'.le
  exact (measureReal_union_le A B).trans ((add_le_add
    (local_window_mass (abs_nonneg _) hp hr0 w.inA)
    (local_window_mass (abs_nonneg _) hp hr0 w.inB)).trans (by linarith))

end OracleCount.GridCone
