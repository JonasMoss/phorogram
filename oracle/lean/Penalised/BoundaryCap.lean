module
public import Penalised.BoundaryWeight
public import Penalised.Scaling
public import Penalised.DKW
import SharpRisk.MassVar
import Mathlib.Tactic

/-! A simultaneous height cap for all admissible empirical bins, by DKW. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

theorem boundary_cap {f : ℝ → ℝ} (hf : H1Density f) {c : ℝ} {w : ℕ → ℝ} (hc : 0<c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      (iidLaw (densLaw f) n).real {X | ¬ HeightCap X (w n) M} ≤ η := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨M+2,by positivity,fun η hη => ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (n:ℝ)*w n^2) atTop atTop := by
    apply (ht.atTop_mul_pos (pow_pos hc 2) (hw.pow 2)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [mul_pow,← mul_assoc,← Real.rpow_mul_natCast hn'.le,← Real.rpow_add hn']
    norm_num
  have hv : Tendsto (fun n : ℕ => 2 * Real.exp (-2 * (n:ℝ) * w n ^ 2)) atTop (𝓝 0) := by
    have hh := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hu.const_mul_atTop (by norm_num : (0:ℝ) < 2)))).const_mul (2:ℝ)
    simpa [Function.comp_def,mul_assoc] using hh
  filter_upwards [hv.eventually_lt_const hη,width_window hc zero_lt_one hw] with n he hn
  have : NeZero n := ⟨by have := hn.1; omega⟩
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  apply le_trans _ ((dkw_intervals (n := n) (densLaw f) hn.2.1.le).trans he.le)
  refine measureReal_mono ?_
  intro X hX
  change ¬ HeightCap X (w n) (M+2) at hX
  unfold HeightCap at hX
  push Not at hX
  obtain ⟨l,r,hl,hr,hwidth,hh⟩ := hX
  have hlr : l < r := by linarith [hn.2.1]
  refine ⟨l,r,hlr.le,?_⟩
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := l) (b := r) (f := ext f) (C := M) (by
      intro t ht
      rw [uIoc_of_le hlr.le] at ht
      exact hM _ (Icc_subset_Icc hl hr (Ioc_subset_Icc_self ht)))
  rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hlr)] at hi
  rw [← hf.law_ext,SharpRisk.densLaw_Ico hf.dens hl hlr.le hr,prim_sub hf.dens.cont]
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [sampleHeight,lt_div_iff₀ (sub_pos.mpr hlr)] at hh
  linarith [(le_abs_self _).trans hi]

end OracleCount.Penalised
