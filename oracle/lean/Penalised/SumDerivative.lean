module
public import Penalised.EmpiricalCell
import Mathlib.Tactic

/-! Convergence of block derivative averages at differentiability points.
The point may be an endpoint and the blocks need not be nested. -/
open MeasureTheory Filter Topology Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem shrinking_average {f : ℝ → ℝ} (hf : H1Density f) {y : ℝ}
    (hy : DifferentiableAt ℝ f y) {l r : ℕ → ℝ}
    (hl : Tendsto l atTop (𝓝 y)) (hr : Tendsto r atTop (𝓝 y))
    (h : ∀ᶠ n in atTop, 0 ≤ l n ∧ l n ≤ y ∧ y ≤ r n ∧ r n ≤ 1 ∧ l n < r n) :
    Tendsto (fun n => cellAverage (deriv f) (l n) (r n)) atTop (𝓝 (deriv f y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := hy.hasDerivAt.isLittleO.def (half_pos hε)
  filter_upwards [h,hl.eventually he,hr.eventually he] with n hn ha hb
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hn
  have hac := hf.ac.mono (show uIcc (l n) (r n) ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le h₄.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc h₀ h₃)
  simp only [smul_eq_mul,Real.norm_eq_abs] at ha hb
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at ha
  rw [abs_of_nonneg (sub_nonneg.mpr h₂)] at hb
  have hd := sub_pos.mpr h₄
  rw [Real.dist_eq,cellAverage,hac.integral_deriv_eq_sub,div_sub' hd.ne',abs_div,
    abs_of_pos hd,div_lt_iff₀ hd]
  have heq : f (r n) - f (l n) - (r n - l n)*deriv f y =
      (f (r n) - f y - (r n - y)*deriv f y) - (f (l n) - f y - (l n - y)*deriv f y) := by ring
  rw [heq]
  refine ((abs_sub _ _).trans (add_le_add hb ha)).trans_lt ?_
  linarith [mul_pos hε hd]

theorem ae_deriv_patch {f : ℝ → ℝ} (hf : H1Density f) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) : ∀ᵐ y ∂volume.restrict (Ioc a b), DifferentiableAt ℝ f y := by
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [hf.ac.ae_differentiableAt] with y hy h
  apply hy
  rw [uIcc_of_le zero_le_one]
  exact ⟨ha.trans h.1.le,h.2.trans hb⟩

end OracleCount.Penalised.Local
