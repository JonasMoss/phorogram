module
public import GridCounts.StableSideLaw
public import GridCounts.StableSlopeInterval
public import GridCounts.StableSite
import Mathlib.Tactic

/-! # A conditional bound on an interior site's chord error

For oracle/notes/ratio-one-general.md §8, zero-price stability.
One may test the entire trace preceding the bin and its total
increment before applying the normal density bound to the interior
site. All locations are deterministic.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local

variable {a b c z R : ℝ}

theorem side_bridge_law (hab : a ≤ b) (hbz : b < z) (hzc : z < c) :
    let Y := fun p => linePath p z - splitChord (linePath p) z b c
    HasLaw Y (gaussianReal 0 ((z-b)*(c-z)/(c-b)).toNNReal) lineLaw ∧
      IndepFun (fun p => (slopeTrace a b p, linePath p c - linePath p b)) Y lineLaw := by
  intro Y
  let B := fun (t : ℝ≥0) p => linePath p (a+t) - linePath p a
  have h : IsPreBrownianReal B lineLaw := (linePath_brownian a).toIsPreBrownianReal
  let q (x : ℝ) := (x-a).toNNReal
  have hq (x : ℝ) (hx : a ≤ x) : (q x : ℝ) = x-a := Real.coe_toNNReal _ (sub_nonneg.mpr hx)
  have haz := hab.trans hbz.le
  have hac := haz.trans hzc.le
  have hq₁ : q b < q z := NNReal.coe_lt_coe.mp (by rw [hq b hab,hq z haz]; linarith)
  have hq₂ : q z < q c := NNReal.coe_lt_coe.mp (by rw [hq z haz,hq c hac]; linarith)
  have hB (x : ℝ) (hx : a ≤ x) (p : Path × Path) :
      B (q x) p = linePath p x - linePath p a := by
    unfold B
    rw [hq x hx,add_sub_cancel]
  have he : Y = sideDeviation B (q b) (q z) (q c) := by
    funext p
    unfold Y sideDeviation splitChord
    rw [hB z haz,hB b hab,hB c hac,hq z haz,hq b hab,hq c hac]
    simp only [sub_sub_sub_cancel_right]
    ring
  rw [he]
  constructor
  · have hd := sideDeviation_law h hq₁ hq₂
    rw [hq z haz,hq b hab,hq c hac,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right] at hd
    exact hd
  · let t : Option ℝ → ℝ≥0 := fun i => match i with
      | some v => q (min b (max a v))
      | none => q c
    have ht (i) : t i ≤ q b ∨ q c ≤ t i := by
      cases i with
      | none => exact Or.inr le_rfl
      | some v => exact Or.inl (Real.toNNReal_mono (sub_le_sub_right (min_le_left b (max a v)) a))
    let f := fun w : Option ℝ → ℝ => (fun v => w (some v), w none - w (some b))
    have hf : Measurable f := Measurable.prodMk
      (Measurable.of_eval fun v => measurable_pi_apply _) (by fun_prop)
    have hx : (fun p => (slopeTrace a b p, linePath p c - linePath p b)) =
        f ∘ (fun p i => B (t i) p) := by
      funext p
      refine Prod.ext (funext fun v => ?_) ?_
      · exact (hB _ (le_min hab (le_max_left a v)) p).symm
      · change linePath p c - linePath p b =
          B (q c) p - B (q (min b (max a b))) p
        rw [max_eq_right hab,min_self,hB c hac,hB b hab,sub_sub_sub_cancel_right]
    rw [hx]
    exact (sideDeviation_indep h hq₁ hq₂ t ht).comp hf measurable_id

theorem side_bridge (hab : a ≤ b) (hbz : b < z) (hzc : z < c) (hR : 0 ≤ R)
    (E : Set ((ℝ → ℝ) × ℝ)) (hE : MeasurableSet E) :
    lineLaw.real {p | (slopeTrace a b p, linePath p c - linePath p b) ∈ E ∧
      |linePath p z - splitChord (linePath p) z b c| ≤ R} ≤
      lineLaw.real {p | (slopeTrace a b p, linePath p c - linePath p b) ∈ E} *
        (2*R / √((z-b)*(c-z)/(c-b))) := by
  let v := (z-b)*(c-z)/(c-b)
  have hv : 0 < v := div_pos (mul_pos (sub_pos.mpr hbz) (sub_pos.mpr hzc))
    (sub_pos.mpr (hbz.trans hzc))
  let X := fun p => (slopeTrace a b p, linePath p c - linePath p b)
  let Y := fun p => linePath p z - splitChord (linePath p) z b c
  have hX : Measurable X := (measurable_slopeTrace _ _).prodMk (by unfold linePath; fun_prop)
  have hY : Measurable Y := by unfold Y splitChord linePath; fun_prop
  obtain ⟨hy,hi⟩ := side_bridge_law hab hbz hzc
  have hb := stable_slope_conditional (X:=X) (Y:=Y) (u:=v) hX hE
    (measurable_const (a:=(0:ℝ))) hY hy hi hv (div_nonneg hR hv.le)
  simp only [sub_zero,abs_div,abs_of_pos hv,div_le_div_iff_of_pos_right hv] at hb
  rw [show 2*(R/v)*√v = 2*R/√v by field_simp; rw [sq_sqrt hv.le]] at hb
  exact hb

end OracleCount.GridCone
