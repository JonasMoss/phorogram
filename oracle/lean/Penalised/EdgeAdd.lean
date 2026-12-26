module
public import Penalised.EdgeBase
import Mathlib.Tactic

/-! Expected patch losses add over adjacent fixed intervals. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

theorem edge_dom {f : ℝ → ℝ} {a b r : ℝ} {n : ℕ} {B : Bins}
    (hf : H1Density f) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hB : FreePartition B) (hr : 0 ≤ r) (X : Fin n → ℝ) :
    0 ≤ edgeLoss f a b r X B ∧ edgeLoss f a b r X B ≤ r*histLoss f X B := by
  refine ⟨mul_nonneg hr (intervalIntegral.integral_nonneg_of_forall hab (fun _ => sq_nonneg _)),?_⟩
  unfold edgeLoss histLoss
  simp_rw [show ∀ t, (histogram X B t - f t)^2 = (f t - histogram X B t)^2 by intro t; ring]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ha hab hb
    (ae_of_all _ (fun _ => sq_nonneg _)) (Local.glue_patch_int hf hB X)) hr

theorem edge_add {f : ℝ → ℝ} {a b d c p δ : ℝ} {w : ℕ → ℝ}
    (hf : H1Density f) (ha : 0 ≤ a) (hab : a < b) (hbd : b < d) (hd : d ≤ 1)
    (hc : 0 < c) (hp : 0 ≤ p) (hδ : 0 < δ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, edgeMean f w p δ a d n = edgeMean f w p δ a b n + edgeMean f w p δ b d n := by
  obtain ⟨M,_,hkeep⟩ := estimator_rate hf hc hp hδ hw
  filter_upwards [hkeep, width_window hc zero_lt_one hw] with n hbound hwidth
  obtain ⟨hcode,hmax⟩ := estimator_spec n hwidth.2.1 hwidth.2.2.1 hp hδ
  let r := (n:ℝ)^(2/3:ℝ)
  let fit := estimator n (w n) p δ
  have hi {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
      Integrable (fun X => edgeLoss f u v r X (fit X)) (iidLaw (densLaw f) n) := by
    have hm := (Local.patch_measurable hcode hf hu huv hv).const_mul r
    refine hbound.int.mono' hm.aestronglyMeasurable (ae_of_all _ fun X => ?_)
    have h := edge_dom hf hu huv hv (hmax X).valid.1 (by unfold r; positivity : 0 ≤ r) X
    exact (Real.norm_of_nonneg h.1).le.trans h.2
  unfold edgeMean
  rw [← integral_add (hi ha hab.le (hbd.le.trans hd)) (hi (ha.trans hab.le) hbd.le hd)]
  apply integral_congr_ae
  refine ae_of_all _ fun X => ?_
  have hint := Local.glue_patch_int hf (hmax X).valid.1 X
  have hu {u v : ℝ} (hu' : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
      uIcc u v ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le huv, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hu' hv
  simp only [edgeLoss,fit,r]
  rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (hu ha hab.le (hbd.le.trans hd)))
    (hint.mono_set (hu (ha.trans hab.le) hbd.le hd))]

end OracleCount.Penalised
