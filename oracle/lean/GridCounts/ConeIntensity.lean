module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # The deterministic integrated-intensity clock

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The Poisson clock
in a shrinking interval is the integral of the rescaled local density.
Uniform continuity on the support gives convergence for every sequence
of such intervals, with the density frozen anywhere inside each one.
-/

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Integrating a uniformly convergent intensity preserves its error
bound on the unit interval. -/
theorem integrated_intensity {f : ℕ → ℝ → ℝ} {D : ℝ}
    (hf : ∀ᶠ n in atTop, ContinuousOn (f n) (Icc 0 1))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : unitInterval, |f n t - D| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : unitInterval,
      |(∫ z in (0:ℝ)..t.val, f n z) - D*t.val| ≤ ε := by
  intro ε hε
  filter_upwards [hf,hl ε hε] with n hc h t
  have hi : IntervalIntegrable (f n) volume 0 t.val :=
    (hc.mono (Icc_subset_Icc le_rfl t.property.2)).intervalIntegrable_of_Icc t.property.1
  have hb : ∀ x ∈ uIoc (0:ℝ) t.val, ‖f n x-D‖ ≤ ε := by
    rw [uIoc_of_le t.property.1]
    intro x hx
    exact h ⟨x,hx.1.le,hx.2.trans t.property.2⟩
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm t.val D, Real.norm_eq_abs, abs_of_nonneg t.property.1] at he
  exact he.trans (mul_le_of_le_one_right hε.le t.property.2)

variable {f : ℝ → ℝ} {a w : ℕ → ℝ} {D m : ℝ}

/-- Rescale the density on a window of width w to a fixed time horizon D.
The reference location r lies in the same window. -/
def windowDensity (f : ℝ → ℝ) (D a w r x : ℝ) := D / f r * f (a+w*x)

theorem windowDensity_close (hf : ContinuousOn f (Icc 0 1))
    (hm : 0 < m) (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hD : 0 < D)
    (hw : Tendsto w atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, 0 ≤ a n ∧ 0 < w n ∧ a n+w n ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ r ∈ Icc (a n) (a n+w n),
      ∀ t : unitInterval, |windowDensity f D (a n) (w n) r t - D| ≤ ε := by
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε*m/D) (by positivity)
  filter_upwards [hi,hw.eventually (gt_mem_nhds hδ)] with n hwin hwd r hr t
  obtain ⟨ha,hw',hb⟩ := hwin
  have hsub : Icc (a n) (a n+w n) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  have ht : a n+w n*t.val ∈ Icc (a n) (a n+w n) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hw'.le t.property.1),
      add_le_add_right (mul_le_of_le_one_right hw'.le t.property.2) _⟩
  have hdist : dist (a n+w n*t.val) r < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,hr.1,hr.2]
  have he := hc _ (hsub ht) _ (hsub hr) hdist
  rw [Real.dist_eq] at he
  have hfr := hl r (hsub hr)
  have hp := hm.trans_le hfr
  unfold windowDensity
  rw [show D/f r*f (a n+w n*t.val)-D = D/f r*(f (a n+w n*t.val)-f r) by
    rw [mul_sub,div_mul_cancel₀ _ hp.ne'],abs_mul,abs_of_pos (div_pos hD hp)]
  refine (mul_le_mul (div_le_div_of_nonneg_left hD.le hm hfr) he.le
    (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

/-- The physical cumulative mass on [a,a+w*t], divided by the
reference mass w*f(r), converges to t uniformly over the window. -/
theorem shrinking_intensity {r : ℕ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hm : 0 < m) (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hD : 0 < D)
    (hw : Tendsto w atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, 0 ≤ a n ∧ 0 < w n ∧ a n+w n ≤ 1)
    (hr : ∀ᶠ n in atTop, r n ∈ Icc (a n) (a n+w n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : unitInterval,
      |D / (w n * f (r n)) * (∫ z in a n..a n + w n*t.val, f z) - D*t.val| ≤ ε := by
  let g := fun n => windowDensity f D (a n) (w n) (r n)
  have hc : ∀ᶠ n in atTop, ContinuousOn (g n) (Icc 0 1) := by
    filter_upwards [hi] with n h
    refine continuousOn_const.mul (hf.comp (f := fun x => a n+w n*x) (by fun_prop) ?_)
    intro x hx
    exact ⟨add_nonneg h.1 (mul_nonneg h.2.1.le hx.1),
      (add_le_add_right (mul_le_of_le_one_right h.2.1.le hx.2) _).trans h.2.2⟩
  have he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : unitInterval, |g n t-D| ≤ ε := by
    intro ε hε
    filter_upwards [windowDensity_close hf hm hl hD hw hi ε hε,hr] with n h hmem
    exact h _ hmem
  intro ε hε
  filter_upwards [integrated_intensity hc he ε hε,hi] with n h hwin t
  specialize h t
  unfold g windowDensity at h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_mul f
    hwin.2.1.ne' (a n),mul_zero,add_zero,smul_eq_mul] at h
  convert h using 3
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end OracleCount.GridCone
