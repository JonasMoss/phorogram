module
public import HaarRisk.NoiseEnvelope
public import HaarRisk.EmpiricalFold
import Mathlib.Tactic

/-! Pathwise control of a tree's root cost by the quadratic increment
sum of the noise perturbation on its own leaves. -/
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk

theorem noise_change {η : ℝ} {T : Tree} (f B C : ℝ → ℝ) (m : ℝ) (hv : T.Valid η 0 1) :
    √(objective f B m T) - √(objective f C m T) ≤
      √(noiseSum (fun x => B x - C x) (T.bins 0 1)) := by
  have hn : 0 ≤ noiseSum (fun x => B x - C x) (T.bins 0 1) :=
    Finset.sum_nonneg fun e he =>
      div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hv.bins_free.proper e he).2.1.le)
  refine tree_sqrt_bound (objective_nonneg f B m hv) (objective_nonneg f C m hv)
    (Real.sqrt_nonneg _) fun y z hy hz => ?_
  rw [Real.sq_sqrt hn,objective,objective,hv.fold_bins,hv.fold_bins,noiseSum,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hw := (hv.bins_free.proper e he).2.1
  have hp := sub_pos.mpr hw
  have hi (u v : ℝ) : y*z * (u^2/(e.2-e.1)) ≤
      (y+z)*(z*(v^2/(e.2-e.1))+y*((u-v)^2/(e.2-e.1))) := by
    field_simp
    nlinarith only [sq_nonneg (z*v-y*(u-v))]
  have hb := mul_nonneg (sq_nonneg m) (SharpRisk.bias_nonneg (f := f) hw.le)
  unfold treeCost
  rw [show B e.2-C e.2-(B e.1-C e.1) = B e.2-B e.1-(C e.2-C e.1) by ring]
  linarith only [hi (B e.2-B e.1) (C e.2-C e.1),mul_nonneg (sq_nonneg z) hb]

end OracleCount.HaarRisk
