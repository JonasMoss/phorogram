module

public import Penalised.Rate
import Mathlib.Tactic

/-! The leftward width-grid approximation also preserves the realised ISE
in the limit, even when an observation lies on a cut. -/

open Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.WidthApprox

private theorem bin_tendsto {f : ℝ → ℝ} (hf : Continuous f) {w a b : ℝ}
    (hw : 0 < w) (ha : 0 ≤ a) (hab : a < b) {n : ℕ} (X : Fin n → ℝ) :
    Tendsto (fun G => binLossOf f X (cut w G a) (cut w G b)) atTop
      (𝓝 (binLossOf f X a b)) := by
  have hl := cut_tendsto hw ha
  have hr := cut_tendsto hw (ha.trans hab.le)
  have hd := hr.sub hl
  have hm := ((prim_cont hf).continuousAt.tendsto.comp hr).sub
    ((prim_cont hf).continuousAt.tendsto.comp hl)
  have hf2 : Continuous (fun x => f x ^ 2) := by fun_prop
  have hi := ((prim_cont hf2).continuousAt.tendsto.comp hr).sub
    ((prim_cont hf2).continuousAt.tendsto.comp hl)
  have hn := sub_ne_zero.mpr hab.ne'
  rw [loss_centered hf hab 0]
  simp only [massErr,sub_zero,zero_mul,← prim_sub hf2]
  apply (hi.add ((((tendsto_const_nhds (x := sampleMass X a b)).sub hm).pow 2).div hd hn)
    |>.sub ((hm.pow 2).div hd hn)).congr'
  filter_upwards [hl.eventually_lt hr hab,leftCDF_eventually hw X ha,
    leftCDF_eventually hw X (ha.trans hab.le)] with G hg h₁ h₂
  rw [loss_centered hf hg 0]
  simp only [massErr,zero_mul,sub_zero,← prim_sub hf2,sampleMass_eq X hg.le,
    sampleMass_eq X hab.le,h₁,h₂, Function.comp_apply, Pi.div_apply]

theorem loss_tendsto {f : ℝ → ℝ} (hf : H1Density f) {w : ℝ} {B : Bins} {n : ℕ}
    (h : Valid w B) (hw : 0 < w) (X : Fin n → ℝ) :
    Tendsto (fun G => histLoss f X (rounded B w G)) atTop (𝓝 (histLoss f X B)) := by
  have hc := hf.dens.cont
  rw [histLoss_ext f X B, h.1.histLoss_cont X hc]
  unfold lossOf
  have ht := tendsto_finsetSum B (fun e he =>
    bin_tendsto hc hw (h.1.proper e he).1 (h.1.proper e he).2.1 X)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with G hG
  obtain ⟨hv,hi⟩ := valid h hw hG
  rw [histLoss_ext f, hv.1.histLoss_cont X hc, lossOf, rounded, Finset.sum_image hi]
  rfl

end OracleCount.Penalised.WidthApprox
