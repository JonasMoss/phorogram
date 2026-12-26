module
public import Penalised.ExpectedTransfer
import Mathlib.Tactic

/-! Transfer of the block approximation to the measurable near-maximiser. -/
open MeasureTheory Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

/-- At critical width any fixed positive total score tolerance has vanishing
effect on the limiting risk constant, conditional on the block approximation. -/
theorem estimator_mise_of_block_approx {f : ℝ → ℝ} {c p δ : ℝ} {w : ℕ → ℝ}
    (hf : H1Density f) (hc : 0 < c) (hp : 0 ≤ p) (hd : 0 < δ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c))
    (ha : BlockApprox f w c p) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * mise f (estimator n (w n) p δ))
      atTop (𝓝 (miseConstant f c p)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hw₀ : Tendsto w atTop (𝓝 0) := by
    apply (hw.div_atTop ht).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (by positivity)
  refine mise_of_block_approx (δ := fun _ => δ) hf hc hp hw
    (by simpa using hw₀.mul_const δ) ha (fun n => estimator n (w n) p δ) ?_
  filter_upwards [width_window hc zero_lt_one hw] with n hn
  obtain ⟨hcode,hmax⟩ := estimator_spec n hn.2.1 hn.2.2.1 hp hd
  exact ⟨hd.le, (hcode.loss_measurable hf (fun X => (hmax X).valid.1)).aestronglyMeasurable,
    ae_of_all _ hmax⟩

end OracleCount.Penalised
