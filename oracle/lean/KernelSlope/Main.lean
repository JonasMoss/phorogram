module

public import KernelSlope.Risk
public import KernelSlope.Variation

/-! # The error of a kernel pilot has small total variation

`kernel_variation` is what Theorem 1 of notes/grid-pilots.md asks of a pilot. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule
variable {f : ℝ → ℝ} {b : ℕ → ℝ}

theorem kernelPilot_continuousOn (hb : ∀ n, 0 < b n) (n : ℕ) (X : Fin n → ℝ) :
    ContinuousOn (kernelPilot (b n) X) (Icc 0 1) :=
  (kernelPilot_contDiff (hb n) X).continuous.continuousOn

/-- The slope is consistent in probability. -/
theorem kernel_slope_prob (h : H1Density f) (hb : ∀ n, 0 < b n) (hb0 : Tendsto b atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => n * b n ^ 3) atTop atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => sampleLaw f n
      {X | η < sqDist (deriv (kernelPilot (b n) X)) (deriv f)}) atTop (𝓝 0) :=
  prob_of_mean (s := fun n X => deriv (kernelPilot (b n) X))
    ((eventually_gt_atTop 0).mono fun n hn => (slope_risk h hn (hb n)).1)
    (kernel_slope_consistent h hb hb0 hnb) hη

/-- **Corollary 3, for Theorem 1.** The total variation of g_b - f on [0,1] tends to zero in
probability. -/
theorem kernel_variation (h : H1Density f) (hb : ∀ n, 0 < b n) (hb0 : Tendsto b atTop (𝓝 0))
    (hnb : Tendsto (fun n : ℕ => n * b n ^ 3) atTop atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ENNReal.ofReal η <
      eVariationOn (fun y => kernelPilot (b n) X y - f y) (Icc 0 1)}) atTop (𝓝 0) :=
  variation_small h (fun n X => kernelPilot_ac (hb n) X)
    (fun n X => by
      rw [kernelPilot_deriv (hb n)]
      exact FrequencyRule.cont_memLp (pilot_fast (hb n) X).slope_cont)
    (fun _ hη => kernel_slope_prob h hb hb0 hnb hη) hη

end OracleCount.KernelSlope
