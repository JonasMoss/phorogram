module
public import GridCounts.StableSlideBridge
public import GridCounts.PriceTrace
import Mathlib.Tactic

/-! # Excising a deterministic segment of Brownian time

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Remove a segment and join the remaining increments at the cut. The
rejoined trace has the original law and is independent of the centered
trace of the removed segment.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def slideTrim (t H : ℝ) (w : Path × Path) (v : ℝ) :=
  if v ≤ t then linePath w (max 0 v) - linePath w 0
  else (linePath w (v+H)-linePath w (t+H))+(linePath w t-linePath w 0)

def slidePiece (t H : ℝ) (w : Path × Path) (v : ℝ) :=
  linePath w (t+min H (max 0 v)) - linePath w t

theorem measurable_slideTrim (t H : ℝ) : Measurable (slideTrim t H) := by
  refine Measurable.of_eval fun v => ?_
  unfold slideTrim linePath
  split <;> fun_prop

theorem measurable_slidePiece (t H : ℝ) : Measurable (slidePiece t H) := by
  refine Measurable.of_eval fun v => ?_
  unfold slidePiece linePath
  fun_prop

private def afterCut (t : ℝ) (p : Path × Path) (v : ℝ) :=
  linePath p (t+max 0 v) - linePath p t

private theorem afterCut_measurable (t : ℝ) : Measurable (afterCut t) := by
  refine Measurable.of_eval fun v => ?_
  unfold afterCut linePath
  fun_prop

private theorem slide_stationary (a b : ℝ) (f : ℝ → ℝ) :
    lineLaw.map (fun p v => linePath p (a+f v)-linePath p a) =
      lineLaw.map (fun p v => linePath p (b+f v)-linePath p b) := by
  let F := fun W : ℝ → ℝ => fun v => W (f v)
  have hm : Measurable F := Measurable.of_eval fun _ => measurable_pi_apply _
  change lineLaw.map (F ∘ priceTrace a) = lineLaw.map (F ∘ priceTrace b)
  rw [← Measure.map_map hm (measurable_priceTrace _),← Measure.map_map hm (measurable_priceTrace _),
    priceTrace_law a b]

private theorem split_afterCut (t : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    IndepFun (slidePiece t H) (afterCut (t+H)) lineLaw := by
  let B := fun (x : ℝ≥0) p => linePath p (t+x) - linePath p t
  let r := H.toNNReal
  have hr : (r:ℝ) = H := coe_toNNReal _ hH
  let j := fun v : ℝ => (⟨(min H (max 0 v)).toNNReal,
    Real.toNNReal_mono (min_le_left _ _)⟩ : Iic r)
  have hj : slidePiece t H = (fun y : Iic r → ℝ => fun v => y (j v)) ∘
      (fun p (q : Iic r) => B q p) := by
    funext p v
    simp only [Function.comp_apply,slidePiece,B,j,
      coe_toNNReal _ (le_min hH (le_max_left 0 v))]
  have he : afterCut (t+H) = (fun y : ℝ≥0 → ℝ => fun v : ℝ => y v.toNNReal) ∘
      (fun p q => B (r+q) p - B r p) := by
    funext p v
    simp only [Function.comp_apply,afterCut,B,sub_sub_sub_cancel_right,NNReal.coe_add,
      hr,coe_toNNReal',max_comm v 0,add_assoc]
  rw [hj,he]
  exact ((linePath_brownian t).toIsPreBrownianReal.indepFun_shift r).symm.comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
    (Measurable.of_eval fun _ => measurable_pi_apply _)

private theorem split_two_cuts {t H : ℝ} (ht : 0 ≤ t) (hH : 0 ≤ H) :
    IndepFun (slidePiece 0 t) (fun p => (afterCut (t+H) p,slidePiece t H p)) lineLaw := by
  let F := fun W : ℝ → ℝ =>
    (fun v => W (H+max 0 v)-W H,fun v => W (min H (max 0 v)))
  have hm : Measurable F := by unfold F; fun_prop
  have he : (fun p => (afterCut (t+H) p,slidePiece t H p)) = F ∘ afterCut t := by
    funext p
    apply Prod.ext <;> funext v
    · simp only [Function.comp_apply,F,afterCut,max_eq_right (add_nonneg hH (le_max_left 0 v)),
        max_eq_right hH,sub_sub_sub_cancel_right,add_assoc]
    · simp only [Function.comp_apply,F,afterCut,slidePiece,
        max_eq_right (le_min hH (le_max_left 0 v))]
  have hs := split_afterCut 0 ht
  rw [zero_add] at hs
  rw [he]
  exact hs.comp measurable_id hm

private theorem join_product {Ω α β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (hi : IndepFun X (fun p => (Y p,Z p)) μ) (hj : IndepFun Y Z μ)
    {f : α × β → δ} (hf : Measurable f) :
    μ.map (fun p => (f (X p,Y p),Z p)) = (((μ.map X).prod (μ.map Y)).map f).prod (μ.map Z) := by
  have hm := hi.map_prod_eq_prod_map_map hx.aemeasurable (hy.prodMk hz).aemeasurable
  rw [hj.map_prod_eq_prod_map_map hy.aemeasurable hz.aemeasurable,← Measure.prodAssoc_prod] at hm
  let g (p : α × β × γ) := (f (p.1,p.2.1),p.2.2)
  have hg : Measurable g := by unfold g; fun_prop
  have h := congrArg (Measure.map g) hm
  rw [Measure.map_map hg (hx.prodMk (hy.prodMk hz)),
    Measure.map_map hg MeasurableEquiv.prodAssoc.measurable] at h
  have h' := Measure.map_prod_map ((μ.map X).prod (μ.map Y)) (μ.map Z)
    hf (show Measurable (id : γ → γ) from measurable_id)
  rw [Measure.map_id] at h'
  exact h.trans h'.symm

private def joinCut (t : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) (v : ℝ) :=
  if v ≤ t then p.1 v else p.2 (v-t) + p.1 t

private theorem measurable_joinCut (t : ℝ) : Measurable (joinCut t) := by
  refine Measurable.of_eval fun v => ?_
  unfold joinCut
  split <;> fun_prop

private theorem slideTrim_join {t : ℝ} (ht : 0 ≤ t) (H : ℝ) :
    slideTrim t H = joinCut t ∘ (fun p => (slidePiece 0 t p,afterCut (t+H) p)) := by
  funext p v
  simp only [slideTrim,Function.comp_apply,joinCut,slidePiece,afterCut,zero_add]
  split
  · rename_i h
    rw [min_eq_right (max_le ht h)]
  · rename_i h
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h)),max_eq_right ht,min_self,
      show t+H+(v-t) = v+H by ring]

private theorem slideTrim_zero {t : ℝ} (ht : 0 ≤ t) : slideTrim t 0 = afterCut 0 := by
  funext p v
  unfold slideTrim afterCut
  rw [zero_add]
  split
  · rfl
  · rename_i h
    rw [add_zero,add_zero,max_eq_right (ht.trans (le_of_not_ge h)),sub_add_sub_cancel]

theorem slideTrim_law {t H : ℝ} (ht : 0 ≤ t) (hH : 0 ≤ H) :
    lineLaw.map (fun w => (slideTrim t H w,slidePiece t H w)) =
      (lineLaw.map (slideTrim 0 0)).prod (lineLaw.map (slidePiece 0 H)) := by
  have h := join_product (measurable_slidePiece 0 t) (afterCut_measurable (t+H))
    (measurable_slidePiece t H) (split_two_cuts ht hH) (split_afterCut t hH).symm
    (measurable_joinCut t)
  have hy : lineLaw.map (afterCut (t+H)) = lineLaw.map (afterCut t) :=
    slide_stationary _ _ (fun v => max 0 v)
  have hz : lineLaw.map (slidePiece t H) = lineLaw.map (slidePiece 0 H) :=
    slide_stationary _ _ (fun v => min H (max 0 v))
  have hi := split_afterCut 0 ht
  rw [zero_add] at hi
  rw [hy,hz,← hi.map_prod_eq_prod_map_map (measurable_slidePiece 0 t).aemeasurable
      (afterCut_measurable t).aemeasurable,
    Measure.map_map (measurable_joinCut t) ((measurable_slidePiece 0 t).prodMk
      (afterCut_measurable t))] at h
  have he := slideTrim_join ht 0
  rw [add_zero,slideTrim_zero ht] at he
  rw [slideTrim_join ht H,slideTrim_zero le_rfl,he]
  exact h

end OracleCount.GridCone
