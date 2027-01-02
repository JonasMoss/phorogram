module
public import GridCounts.StableSideBridge
import Mathlib.Tactic

/-! # Conditioning a site on the exterior of its interval

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Center the path at zero. The deviation at a fixed interior site from
the chord through the two endpoints is independent of the exterior
trace. Given this trace, translate the centered Gaussian by the chord
height to integrate a test of the interior height.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {b c z v : ℝ}

def outsideTrace (b c : ℝ) (p : Path × Path) (v : ℝ) : ℝ :=
  linePath p (if v ≤ b then max 0 v else max c v) - linePath p 0

theorem measurable_outsideTrace (b c : ℝ) : Measurable (outsideTrace b c) := by
  refine Measurable.of_eval fun v => ?_
  unfold outsideTrace linePath
  fun_prop

theorem outsideTrace_of_le (hv : 0 ≤ v) (hvb : v ≤ b) (c : ℝ) (p : Path × Path) :
    outsideTrace b c p v = linePath p v - linePath p 0 := by
  rw [outsideTrace,ite_eq_left hvb,max_eq_right hv]

theorem outsideTrace_of_ge (hbc : b < c) (hcv : c ≤ v) (p : Path × Path) :
    outsideTrace b c p v = linePath p v - linePath p 0 := by
  rw [outsideTrace,ite_eq_right (hbc.trans_le hcv).not_ge,max_eq_right hcv]

theorem outsideTrace_indep (hb : 0 ≤ b) (hbz : b < z) (hzc : z < c) :
    IndepFun (outsideTrace b c)
      (fun p => linePath p z - splitChord (linePath p) z b c) lineLaw := by
  let B := fun (x : ℝ≥0) p => linePath p x - linePath p 0
  have h : IsPreBrownianReal B lineLaw := by
    simpa only [zero_add,B] using (linePath_brownian 0).toIsPreBrownianReal
  have hz := hb.trans hbz.le
  have hc := hz.trans hzc.le
  have h₁ : b.toNNReal < z.toNNReal := NNReal.coe_lt_coe.mp (by
    rwa [coe_toNNReal _ hb,coe_toNNReal _ hz])
  have h₂ : z.toNNReal < c.toNNReal := NNReal.coe_lt_coe.mp (by
    rwa [coe_toNNReal _ hz,coe_toNNReal _ hc])
  let t (v : ℝ) := (if v ≤ b then max 0 v else max c v).toNNReal
  have ht (v) : t v ≤ b.toNNReal ∨ c.toNNReal ≤ t v := by
    unfold t
    split
    · exact Or.inl (Real.toNNReal_mono (max_le hb (by assumption)))
    · exact Or.inr (Real.toNNReal_mono (le_max_left _ _))
  have he : outsideTrace b c = fun p i => B (t i) p := by
    funext p i
    unfold outsideTrace B t
    rw [coe_toNNReal _ (by split; exact le_max_left _ _; exact hc.trans (le_max_left _ _))]
  have hd : (fun p => linePath p z - splitChord (linePath p) z b c) =
      sideDeviation B b.toNNReal z.toNNReal c.toNNReal := by
    funext p
    simp only [sideDeviation,B,coe_toNNReal _ hb,coe_toNNReal _ hz,coe_toNNReal _ hc,
      sub_sub_sub_cancel_right,splitChord]
    ring
  rw [he,hd]
  exact sideDeviation_indep h h₁ h₂ t ht

private def slideShift (b z c : ℝ) (E : Set ((ℝ → ℝ) × ℝ)) :=
  (fun w : (ℝ → ℝ) × ℝ => (w.1,w.2 + splitChord w.1 z b c)) ⁻¹' E

private theorem measurableSet_slideShift {E : Set ((ℝ → ℝ) × ℝ)} (hE : MeasurableSet E) :
    MeasurableSet (slideShift b z c E) := by
  refine hE.preimage ?_
  unfold splitChord
  fun_prop

private theorem slide_slice {E : Set ((ℝ → ℝ) × ℝ)} (hE : MeasurableSet E)
    (W : ℝ → ℝ) (s : ℝ≥0) :
    (gaussianReal (splitChord W z b c) s).real {y | (W,y) ∈ E} =
      (gaussianReal 0 s).real (Prod.mk W ⁻¹' slideShift b z c E) := by
  have he := gaussianReal_map_add_const (μ := 0) (v := s) (splitChord W z b c)
  rw [zero_add] at he
  have hm : MeasurableSet {y | (W,y) ∈ E} := hE.preimage measurable_prodMk_left
  rw [← he,measureReal_def,Measure.map_apply (by fun_prop) hm]
  rfl

theorem slide_bridge_integrable (_hb : 0 ≤ b) (_hbz : b < z) (_hzc : z < c)
    (E : Set ((ℝ → ℝ) × ℝ)) (hE : MeasurableSet E) :
    Integrable (fun W => (gaussianReal (splitChord W z b c)
      ((z-b)*(c-z)/(c-b)).toNNReal).real {y | (W,y) ∈ E}) (lineLaw.map (outsideTrace b c)) := by
  simp_rw [slide_slice hE]
  exact Measure.integrable_measure_prodMk_left (measurableSet_slideShift hE) (measure_ne_top _ _)

theorem slide_bridge_mass (hb : 0 ≤ b) (hbz : b < z) (hzc : z < c)
    (E : Set ((ℝ → ℝ) × ℝ)) (hE : MeasurableSet E) :
    lineLaw.real {p | (outsideTrace b c p,linePath p z - linePath p 0) ∈ E} =
      ∫ W, (gaussianReal (splitChord W z b c) ((z-b)*(c-z)/(c-b)).toNNReal).real
        {y | (W,y) ∈ E} ∂(lineLaw.map (outsideTrace b c)) := by
  let X := outsideTrace b c
  let Y := fun p => linePath p z - splitChord (linePath p) z b c
  have hx := measurable_outsideTrace b c
  have hy : Measurable Y := by unfold Y splitChord linePath; fun_prop
  have hi : IndepFun X Y lineLaw := outsideTrace_indep hb hbz hzc
  have hp := hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  have hY : lineLaw.map Y = gaussianReal 0 ((z-b)*(c-z)/(c-b)).toNNReal :=
    (side_bridge_law hb hbz hzc).1.map_eq
  rw [hY] at hp
  have he : {p | (outsideTrace b c p,linePath p z - linePath p 0) ∈ E} =
      (fun p => (X p,Y p)) ⁻¹' slideShift b z c E := by
    ext p
    have hadd : Y p + splitChord (X p) z b c = linePath p z - linePath p 0 := by
      unfold X Y splitChord
      rw [outsideTrace_of_le hb le_rfl,outsideTrace_of_ge (hbz.trans hzc) le_rfl,
        sub_sub_sub_cancel_right]
      ring
    change (X p,linePath p z - linePath p 0) ∈ E ↔ (X p,Y p + splitChord (X p) z b c) ∈ E
    rw [hadd]
  have hm : MeasurableSet (slideShift b z c E) := measurableSet_slideShift hE
  rw [he,measureReal_def,← Measure.map_apply (hx.prodMk hy) hm,hp,Measure.prod_apply hm]
  simp_rw [slide_slice hE]
  exact (integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
    (.of_forall fun _ => measure_lt_top _ _)).symm

end OracleCount.GridCone
