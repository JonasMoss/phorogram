module
public import GridCounts.StableSlideVariance
import Mathlib.Tactic

/-! # Translating an event to a later site in the same bridge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the exterior trace before translating the height. Only the source
and target events need to be measurable, since the comparison on each
trace uses a single real translation.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def slidePoint (b c p : ℝ) (w : Path × Path) :=
  (outsideTrace b c w,linePath w p-linePath w 0)

theorem measurable_slidePoint (b c p : ℝ) : Measurable (slidePoint b c p) :=
  (measurable_outsideTrace b c).prodMk (by unfold linePath; fun_prop)

theorem slide_translate {b c p z : ℝ} (hb : 0 ≤ b) (hp : b < p) (hpz : p < z)
    (hz : z-b ≤ (c-b)/4) (hne : z-b ≤ 4*(p-b))
    {E F : Set ((ℝ → ℝ) × ℝ)} (he : MeasurableSet E) (hf : MeasurableSet F)
    (v : (ℝ → ℝ) → ℝ)
    (h : ∀ W y, (W,y) ∈ E → (z-p)*(v W-edgeSlope W b c)^2 ≤ 1 ∧ (W,y+(z-p)*v W) ∈ F) :
    lineLaw.real (slidePoint b c p ⁻¹' E) ≤ 2*exp 1 * lineLaw.real (slidePoint b c z ⁻¹' F) := by
  have hzc : z < c := by linarith only [hp,hpz,hz]
  unfold slidePoint Set.preimage
  rw [slide_bridge_mass hb hp (hpz.trans hzc) E he,slide_bridge_mass hb (hp.trans hpz) hzc F hf,
    ← integral_const_mul]
  refine integral_mono (slide_bridge_integrable hb hp (hpz.trans hzc) E he)
    ((slide_bridge_integrable hb (hp.trans hpz) hzc F hf).const_mul _) fun W => ?_
  let A := Prod.mk W ⁻¹' E
  change (slideLaw W b c p).real A ≤ 2*exp 1 * (slideLaw W b c z).real (Prod.mk W ⁻¹' F)
  rcases A.eq_empty_or_nonempty with ha|⟨y,hy⟩
  · rw [ha,measureReal_empty]
    positivity
  have hm : MeasurableSet A := he.preimage measurable_prodMk_left
  refine (slideLaw_move hp hpz hz hne (h W y hy).1 hm).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (by unfold slideLaw; exact measure_ne_top _ _)) (by positivity))
  intro Y hY
  simpa only [mem_preimage,sub_add_cancel] using (h W (Y-(z-p)*v W) hY).2

theorem slide_translate_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {b c p z : ℝ} (hb : 0 ≤ b) (hp : b < p) (hpz : p < z)
    (hz : z-b ≤ (c-b)/4) (hne : z-b ≤ 4*(p-b))
    {E F : Set (Ω × ((ℝ → ℝ) × ℝ))} (he : MeasurableSet E) (hf : MeasurableSet F)
    (v : Ω → (ℝ → ℝ) → ℝ)
    (h : ∀ x W y, (x,W,y) ∈ E → (z-p)*(v x W-edgeSlope W b c)^2 ≤ 1 ∧
      (x,W,y+(z-p)*v x W) ∈ F) :
    (μ.prod lineLaw).real {x | (x.1,slidePoint b c p x.2) ∈ E} ≤
      2*exp 1 * (μ.prod lineLaw).real {x | (x.1,slidePoint b c z x.2) ∈ F} := by
  let B (t : ℝ) (G : Set (Ω × ((ℝ → ℝ) × ℝ))) :=
    {x : Ω × (Path × Path) | (x.1,slidePoint b c t x.2) ∈ G}
  have hm (t : ℝ) {G} (hg : MeasurableSet G) : MeasurableSet (B t G) :=
    hg.preimage (measurable_fst.prodMk ((measurable_slidePoint b c t).comp measurable_snd))
  have hid (t : ℝ) {G} (hg : MeasurableSet G) : (μ.prod lineLaw).real (B t G) =
      ∫ x, lineLaw.real (Prod.mk x ⁻¹' B t G) ∂μ := by
    rw [measureReal_def,Measure.prod_apply (hm t hg)]
    exact (integral_toReal (measurable_measure_prodMk_left (hm t hg)).aemeasurable
      (.of_forall fun _ => measure_lt_top _ _)).symm
  have hi (t : ℝ) {G} (hg : MeasurableSet G) :
      Integrable (fun x => lineLaw.real (Prod.mk x ⁻¹' B t G)) μ :=
    Measure.integrable_measure_prodMk_left (hm t hg) (measure_ne_top _ _)
  change (μ.prod lineLaw).real (B p E) ≤ 2*exp 1 * (μ.prod lineLaw).real (B z F)
  rw [hid p he,hid z hf,← integral_const_mul]
  refine integral_mono (hi p he) ((hi z hf).const_mul _) fun x => ?_
  exact slide_translate hb hp hpz hz hne (he.preimage (measurable_prodMk_left (x := x)))
    (hf.preimage (measurable_prodMk_left (x := x))) (v x) (h x)

end OracleCount.GridCone
