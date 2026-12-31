module
public import GridCounts.StableSlideTrim
public import GridCounts.StableSlideTranslate
import Mathlib.Tactic

/-! # Reinserting a piece of Brownian time

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The exterior of the enlarged interval and the height at the cut can be recovered from the compressed trace and the increment of the removed piece.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

abbrev SlideView := (ℝ → ℝ) × (ℝ → ℝ) × ℝ

def slideView (b c H t : ℝ) (w : Path × Path) : SlideView :=
  (slidePiece t H w, outsideTrace b (c+H) w, linePath w t-linePath w 0)

def slideJoin (b c H : ℝ) (X W : ℝ → ℝ) (v : ℝ) : ℝ :=
  if v ≤ b then W v else W (max c (v-H)) + X H

def slideRestore (b c H : ℝ) (w : SlideView) : SlideView :=
  (w.1,slideJoin b c H w.1 w.2.1,w.2.2)

theorem measurable_slideView (b c H t : ℝ) : Measurable (slideView b c H t) :=
  (measurable_slidePiece _ _).prodMk (measurable_slidePoint b (c+H) t)

theorem measurable_slideRestore (b c H : ℝ) : Measurable (slideRestore b c H) := by
  refine measurable_fst.prodMk (Measurable.prodMk (Measurable.of_eval fun v => ?_) (by fun_prop))
  unfold slideJoin
  split <;> fun_prop

variable {b c H t : ℝ}

private def slideRead (b c t : ℝ) (w : (ℝ → ℝ) × (ℝ → ℝ)) : SlideView :=
  (w.2,(fun v => w.1 (if v ≤ b then max 0 v else max c v)),w.1 t)

private theorem measurable_slideRead (b c t : ℝ) : Measurable (slideRead b c t) := by
  unfold slideRead
  exact measurable_snd.prodMk ((Measurable.of_eval fun _ => by fun_prop).prodMk (by fun_prop))

private theorem slide_restore_eq (hb : 0 ≤ b) (hbt : b < t) (htc : t < c) (hh : 0 ≤ H)
    (w : Path × Path) :
    slideRestore b c H (slideRead b c t (slideTrim t H w,slidePiece t H w)) =
      slideView b c H t w := by
  have ht := hb.trans hbt.le
  have hc := ht.trans htc.le
  refine Prod.ext rfl (Prod.ext (funext fun v => ?_) ?_)
  · change slideJoin b c H (slidePiece t H w)
      (fun v => slideTrim t H w (if v ≤ b then max 0 v else max c v)) v = _
    by_cases hv : v ≤ b
    · have hv' := (max_le hb hv).trans hbt.le
      simp [slideJoin,slideTrim,outsideTrace,slideView,hv,hv']
    have hm : ¬ max c (v-H) ≤ b := not_le.mpr ((hbt.trans htc).trans_le (le_max_left _ _))
    have hn : ¬ max c (v-H) ≤ t := not_le.mpr (htc.trans_le (le_max_left _ _))
    simp only [slideJoin,slideTrim,slidePiece,outsideTrace,slideView,ite_eq_right hv,
      ite_eq_right hm, max_eq_right (le_max_left c (v-H)),ite_eq_right hn,max_eq_right hh,
      min_self,← max_add_add_right,sub_add_cancel]
    ring
  change slideTrim t H w t = _
  simp [slideTrim,ht,slideView]

private theorem slide_read_at_zero (hb : 0 ≤ b) (hbt : b < t) (htc : t < c)
    (w : Path × Path) (X : ℝ → ℝ) :
    slideRead b c t (slideTrim 0 0 w,X) = (X,slidePoint b c t w) := by
  have he (z : ℝ) (hz : 0 ≤ z) : slideTrim 0 0 w z = linePath w z-linePath w 0 := by
    unfold slideTrim
    split <;> simp [hz]
  refine Prod.ext rfl (Prod.ext (funext fun v => he _ ?_) (he t (hb.trans hbt.le)))
  split
  · exact le_max_left _ _
  exact (hb.trans (hbt.trans htc).le).trans (le_max_left _ _)


theorem slideView_mass (hb : 0 ≤ b) (hbt : b < t) (htc : t < c) (hh : 0 ≤ H)
    {E : Set SlideView} (he : MeasurableSet E) :
    lineLaw.real (slideView b c H t ⁻¹' E) =
      ((lineLaw.map (slidePiece 0 H)).prod lineLaw).real
        {v | slideRestore b c H (v.1,slidePoint b c t v.2) ∈ E} := by
  let F := slideRead b c t ⁻¹' (slideRestore b c H ⁻¹' E)
  have hf : MeasurableSet F := (he.preimage
    (measurable_slideRestore _ _ _)).preimage (measurable_slideRead _ _ _)
  have h₁ : slideView b c H t ⁻¹' E =
      (fun w => (slideTrim t H w, slidePiece t H w)) ⁻¹' F := by
    ext w
    exact Iff.of_eq (congrArg (· ∈ E) (slide_restore_eq hb hbt htc hh w).symm)
  let μ := lineLaw.map (slidePiece 0 H)
  have hm : Measurable (Prod.map (slideTrim 0 0) (id : (ℝ → ℝ) → ℝ → ℝ)) :=
    (measurable_slideTrim _ _).prodMap measurable_id
  have hm' := Measure.map_prod_map lineLaw μ (measurable_slideTrim 0 0)
    (measurable_id (α := ℝ → ℝ))
  rw [Measure.map_id] at hm'
  rw [h₁,← map_measureReal_apply ((measurable_slideTrim t H).prodMk
    (measurable_slidePiece t H)) hf,slideTrim_law (hb.trans hbt.le) hh,hm',
    map_measureReal_apply hm hf,← Measure.prod_swap (μ := μ) (ν := lineLaw),
    map_measureReal_apply measurable_swap (hf.preimage hm)]
  congr 1
  ext v
  change slideRestore b c H (slideRead b c t (slideTrim 0 0 v.2,v.1)) ∈ E ↔ _
  rw [slide_read_at_zero hb hbt htc]
  rfl

end OracleCount.GridCone
