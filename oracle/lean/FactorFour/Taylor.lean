module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-! Second order expansion at a critical point, in any normed space. -/
open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : E → ℝ}

/-- Half the second derivative at 0. -/
def quad (Ψ : E → ℝ) (h : E) : ℝ := fderiv ℝ (fderiv ℝ Ψ) 0 h h / 2

theorem quad_cont : Continuous (quad Ψ) :=
  ((fderiv ℝ (fderiv ℝ Ψ) 0).continuous.clm_apply continuous_id).div_const 2

theorem quad_smul (r : ℝ) (h : E) : quad Ψ (r • h) = r^2 * quad Ψ h := by
  simp only [quad,map_smul,smul_apply,smul_eq_mul]; ring

private theorem near (hc : ContDiffAt ℝ 2 Ψ 0) :
    HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) 0) 0 ∧ ∀ᶠ h in 𝓝 (0:E), DifferentiableAt ℝ Ψ h :=
  ⟨((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt,
    (hc.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)⟩

theorem quad_approx (hc : ContDiffAt ℝ 2 Ψ 0) (h0 : fderiv ℝ Ψ 0 = 0) {e : ℝ} (he : 0 < e) :
    ∃ ρ > 0, ∀ h : E, ‖h‖ < ρ → |Ψ h - Ψ 0 - quad Ψ h| ≤ e * ‖h‖^2 := by
  obtain ⟨hd,hn⟩ := near hc
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).def he
  simp only [zero_add,h0,sub_zero] at h1
  obtain ⟨ρ,hρ,hb⟩ := Metric.eventually_nhds_iff.mp (h1.and hn)
  refine ⟨ρ,hρ,fun h hh => ?_⟩
  have hr (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ‖r • h‖ ≤ ‖h‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  have hder (r : ℝ) (h' : r ∈ Icc (0:ℝ) 1) : HasDerivWithinAt
      (fun r : ℝ => Ψ (r • h) - r^2 * quad Ψ h)
      (fderiv ℝ Ψ (r • h) h - (2*r) * quad Ψ h) (Icc 0 1) r := by
    have a := (hb (y := r • h) (by simpa using (hr r h').trans_lt hh)).2.hasFDerivAt
    have b : HasDerivAt (fun r : ℝ => r • h) h r := by simpa using (hasDerivAt_id r).smul_const h
    have d : HasDerivAt (fun r : ℝ => r^2 * quad Ψ h) (2*r * quad Ψ h) r := by
      simpa using (hasDerivAt_pow 2 r).mul_const (quad Ψ h)
    exact ((a.comp_hasDerivAt r b).sub d).hasDerivWithinAt
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01' hder (C := e*‖h‖^2) fun r h' => by
    have hq := (hb (y := r • h) (by simpa using (hr r (Ico_subset_Icc_self h')).trans_lt hh)).1
    have he' : fderiv ℝ Ψ (r • h) h - 2*r*quad Ψ h =
        (fderiv ℝ Ψ (r • h) - fderiv ℝ (fderiv ℝ Ψ) 0 (r • h)) h := by
      simp only [quad,map_smul,sub_apply,smul_apply,smul_eq_mul]; ring
    rw [he']
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (hq.trans (mul_le_mul_of_nonneg_left
      (hr r (Ico_subset_Icc_self h')) he.le)) (norm_nonneg _)).trans (by rw [sq,mul_assoc])
  convert hm using 1
  simp [Real.norm_eq_abs]
  ring_nf

set_option maxSynthPendingDepth 3 in
theorem second_line (hc : ContDiffAt ℝ 2 Ψ 0) (v : E) :
    iteratedDeriv 2 (fun r : ℝ => Ψ (r • v)) 0 = 2 * quad Ψ v := by
  obtain ⟨hd,hn⟩ := near hc
  have hl (r : ℝ) : HasDerivAt (fun r : ℝ => r • v) v r := by
    simpa using (hasDerivAt_id r).smul_const v
  have hz : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 0) := by
    simpa using (hl 0).continuousAt.tendsto
  have h1 : deriv (fun r : ℝ => Ψ (r • v)) =ᶠ[𝓝 0] fun r => fderiv ℝ Ψ (r • v) v := by
    filter_upwards [hz.eventually hn] with r hr
    exact (hr.hasFDerivAt.comp_hasDerivAt r (hl r)).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,h1.deriv_eq]
  have hd' : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) 0) ((0:ℝ) • v) := by simpa using hd
  have := ((hd'.comp_hasDerivAt (0:ℝ) (hl 0)).clm_apply (hasDerivAt_const (0:ℝ) v)).deriv
  simp only [Function.comp_def] at this
  rw [this,map_zero,add_zero,quad]
  ring

end OracleCount.FactorFour
