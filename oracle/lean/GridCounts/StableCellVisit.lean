module
public import GridCounts.StableSlopeTrace
public import GridCounts.StableSlopeInterval
import Mathlib.Tactic

/-! # Conditional visits to the starting height of a cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
After observing the path from a to b, a visit at z restricts the next
increment to an interval of length 2H. The location of this interval
depends on the distance from the starting height.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def cellVisits (a D H : ℝ) (W : ℝ → ℝ) (I : Finset ℕ) :=
  (I.filter fun j : ℕ => |W (a+j*D)-W a| ≤ H).card

def cellHit (a H z : ℝ) := {p | |linePath p z - linePath p a| ≤ H}

def cellKnown (a b : ℝ) (E : Set (Path × Path)) : Prop :=
  ∃ F, MeasurableSet F ∧ E = slopeTrace a b ⁻¹' F

variable {a b H z : ℝ} {E : Set (Path × Path)}

theorem cellKnown.measurableSet (he : cellKnown a b E) : MeasurableSet E := by
  obtain ⟨F,hF,rfl⟩ := he
  exact hF.preimage (measurable_slopeTrace _ _)

theorem cellKnown.hit (he : cellKnown a b E) (hab : a ≤ b) (hbz : b < z) :
    cellKnown a z (E ∩ cellHit a H z) := by
  obtain ⟨F,hF,rfl⟩ := he
  let f (w : ℝ → ℝ) := fun t => w (min b (max a t))
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨f ⁻¹' F ∩ {w | |w z| ≤ H}, (hF.preimage hf).inter
    (measurableSet_le (show Measurable (fun w : ℝ → ℝ => |w z|) by fun_prop) measurable_const),?_⟩
  have h₁ (p) : f (slopeTrace a z p) = slopeTrace a b p := by
    funext t
    have h := le_min hab (le_max_left a t)
    have h' := (min_le_left b (max a t)).trans hbz.le
    simp only [f,slopeTrace,max_eq_right h,min_eq_right h']
  have h₂ (p) : slopeTrace a z p z = linePath p z - linePath p a := by
    simp only [slopeTrace,max_eq_right (hab.trans hbz.le),min_self]
  ext p
  simp only [mem_inter_iff,mem_preimage,cellHit,mem_ofPred,h₁,h₂]

theorem cellKnown.bound (he : cellKnown a b E) (hab : a ≤ b) (hbz : b < z) (hH : 0 ≤ H) :
    lineLaw.real (E ∩ cellHit a H z) ≤ lineLaw.real E * (2*H/√(z-b)) := by
  obtain ⟨F,hF,rfl⟩ := he
  let Y := fun p => linePath p z - linePath p b
  let g := fun w : ℝ → ℝ => -w b
  have hg : Measurable g := (measurable_pi_apply b).neg
  have hy : Measurable Y := by unfold Y linePath; fun_prop
  have hv := sub_pos.mpr hbz
  have h := stable_slope_conditional (measurable_slopeTrace a b) hF (hg.div_const (z-b)) hy
    (slopeTrace_law hbz) (slopeTrace_indep hab hbz) hv (div_nonneg hH hv.le)
  have hm (p) : Y p - g (slopeTrace a b p) = linePath p z - linePath p a := by
    simp only [Y,g,slopeTrace,max_eq_right hab,min_self]
    ring
  simp only [← sub_div,hm,abs_div,abs_of_pos hv,div_le_div_iff_of_pos_right hv] at h
  rw [show 2*(H/(z-b))*√(z-b) = 2*H/√(z-b) by field_simp; rw [sq_sqrt hv.le]] at h
  exact h

end OracleCount.GridCone
