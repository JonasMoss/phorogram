module
public import GridCounts.StableSlideView
import Mathlib.Tactic

/-! # Moving a Brownian segment inside a fixed exterior

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Cut out the segment, translate its initial height in the shorter bridge, then put it back. The direction may depend on both the exterior and the centered increments of the piece.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def slideResidual (b c H : ℝ) (X W : ℝ → ℝ) :=
  (W (c+H)-W b-X H)/(c-b)

variable {b c p z H : ℝ}

theorem slideView_move (hb : 0 ≤ b) (hp : b < p) (hpz : p < z) (hz : z-b ≤ (c-b)/4)
    (hne : z-b ≤ 4*(p-b)) (hH : 0 ≤ H)
    {E F : Set SlideView} (he : MeasurableSet E) (hf : MeasurableSet F)
    (v : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (h : ∀ X W y, (X,W,y) ∈ E →
      (z-p)*(v X W-slideResidual b c H X W)^2 ≤ 1 ∧ (X,W,y+(z-p)*v X W) ∈ F) :
    lineLaw.real (slideView b c H p ⁻¹' E) ≤
      2*exp 1 * lineLaw.real (slideView b c H z ⁻¹' F) := by
  have hzc : z < c := by linarith
  have hcb := hp.trans (hpz.trans hzc)
  have hj (X W : ℝ → ℝ) : slideResidual b c H X (slideJoin b c H X W) = edgeSlope W b c := by
    have hh : ¬ c+H ≤ b := by linarith
    simp [slideResidual,slideJoin,edgeSlope,hh]
    ring
  rw [slideView_mass hb hp (hpz.trans hzc) hH he,slideView_mass hb (hp.trans hpz) hzc hH hf]
  let μ := lineLaw.map (slidePiece 0 H)
  let : IsProbabilityMeasure μ := by unfold μ; infer_instance
  refine slide_translate_prod μ hb hp hpz hz hne (he.preimage (measurable_slideRestore b c H))
    (hf.preimage (measurable_slideRestore b c H)) (fun X W => v X (slideJoin b c H X W)) ?_
  intro X W y hy
  have h' := h X (slideJoin b c H X W) y hy
  rw [hj] at h'
  exact h'

theorem slidePiece_height {q : ℝ} (w : Path × Path) (hp : p ≤ q) (hq : q ≤ p+H) :
    linePath w p - linePath w 0 + slidePiece p H w (q-p) = linePath w q-linePath w 0 := by
  rw [slidePiece,max_eq_right (sub_nonneg.mpr hp),min_eq_right (by linarith : q-p ≤ H),
    add_sub_cancel]
  ring

end OracleCount.GridCone
