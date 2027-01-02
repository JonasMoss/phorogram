module
public import GridCounts.StableSideBridge
import Mathlib.Tactic

/-! # An interior bridge test after observing earlier sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
After observing the trace up to b, retain the original chord from
a to c. Its difference from the new chord is known, so the density
bound still applies. The observation at z may then be added.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def stripKnown (l b c : ℝ) (E : Set (Path × Path)) : Prop :=
  ∃ F : Set ((ℝ → ℝ) × ℝ), MeasurableSet F ∧
    E = {p | (slopeTrace l b p,linePath p c - linePath p b) ∈ F}

def stripHit (a c H z : ℝ) := {p | |linePath p z - splitChord (linePath p) z a c| ≤ H}

variable {l a b c H z : ℝ} {E : Set (Path × Path)}

theorem stripKnown.measurableSet (he : stripKnown l b c E) : MeasurableSet E := by
  obtain ⟨F,hF,rfl⟩ := he
  exact hF.preimage ((measurable_slopeTrace _ _).prodMk (by unfold linePath; fun_prop))

theorem stripKnown.hit (he : stripKnown l b c E) (hla : l ≤ a) (hab : a ≤ b) (hbz : b < z) :
    stripKnown l z c (E ∩ stripHit a c H z) := by
  obtain ⟨F,hF,rfl⟩ := he
  let f := fun w : (ℝ → ℝ) × ℝ => (fun t => w.1 (min b (max l t)),w.2+w.1 z-w.1 b)
  let g := fun w : (ℝ → ℝ) × ℝ => w.1 z - (w.1 a+(z-a)/(c-a)*(w.2+w.1 z-w.1 a))
  have hf : Measurable f := Measurable.prodMk
    (Measurable.of_eval fun _ => by fun_prop) (by fun_prop)
  have hg : Measurable g := by unfold g; fun_prop
  refine ⟨f ⁻¹' F ∩ {w | |g w| ≤ H}, (hF.preimage hf).inter
    (measurableSet_le hg.abs measurable_const),?_⟩
  ext p
  let X := (slopeTrace l z p,linePath p c-linePath p z)
  have ht (v : ℝ) (hv : l ≤ v) (hvz : v ≤ z) : X.1 v = linePath p v - linePath p l := by
    simp only [X,slopeTrace,max_eq_right hv,min_eq_right hvz]
  have h₁ : f X = (slopeTrace l b p,linePath p c-linePath p b) := by
    refine Prod.ext (funext fun t => ?_) ?_
    · change X.1 (min b (max l t)) = _
      rw [ht _ (le_min (hla.trans hab) (le_max_left _ _)) ((min_le_left _ _).trans hbz.le)]
      rfl
    · change X.2+X.1 z-X.1 b = _
      rw [ht _ ((hla.trans hab).trans hbz.le) le_rfl,ht _ (hla.trans hab) hbz.le]
      dsimp [X]; ring
  have h₂ : g X = linePath p z - splitChord (linePath p) z a c := by
    unfold g
    rw [ht _ ((hla.trans hab).trans hbz.le) le_rfl,ht _ hla (hab.trans hbz.le)]
    dsimp [X,splitChord]; ring
  change (_ ∈ F ∧ |_ - _| ≤ H) ↔ f X ∈ F ∧ |g X| ≤ H
  rw [h₁,h₂]

theorem stripKnown.bound (he : stripKnown l b c E) (hla : l ≤ a) (hab : a ≤ b)
    (hbz : b < z) (hzc : z < c) (hH : 0 ≤ H) :
    lineLaw.real (E ∩ stripHit a c H z) ≤
      lineLaw.real E * (2*H / √((z-b)*(c-z)/(c-b))) := by
  obtain ⟨F,hF,rfl⟩ := he
  let v := (z-b)*(c-z)/(c-b)
  have hv : 0 < v := div_pos (mul_pos (sub_pos.mpr hbz) (sub_pos.mpr hzc))
    (sub_pos.mpr (hbz.trans hzc))
  let X := fun p => (slopeTrace l b p, linePath p c - linePath p b)
  let Y := fun p => linePath p z - splitChord (linePath p) z b c
  let g := fun w : (ℝ → ℝ) × ℝ => w.1 a+(z-a)/(c-a)*(w.2+w.1 b-w.1 a) -
    (w.1 b+(z-b)/(c-b)*w.2)
  have hg : Measurable g := by unfold g; fun_prop
  have hX : Measurable X := (measurable_slopeTrace _ _).prodMk (by unfold linePath; fun_prop)
  have hY : Measurable Y := by unfold Y splitChord linePath; fun_prop
  have hm (p) : Y p - g (X p) = linePath p z - splitChord (linePath p) z a c := by
    simp only [Y,g,X,slopeTrace,max_eq_right hla,max_eq_right (hla.trans hab),
      min_eq_right hab,min_self,splitChord]
    ring
  obtain ⟨hy,hi⟩ := side_bridge_law (hla.trans hab) hbz hzc
  have h := stable_slope_conditional (X:=X) (Y:=Y) (u:=v) hX hF
    (hg.div_const v) hY hy hi hv (div_nonneg hH hv.le)
  simp only [← sub_div,hm,abs_div,abs_of_pos hv,div_le_div_iff_of_pos_right hv] at h
  rw [show 2*(H/v)*√v = 2*H/√v by field_simp; rw [sq_sqrt hv.le]] at h
  exact h

end OracleCount.GridCone
