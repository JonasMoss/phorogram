module
public import GridCounts.StableRamp
public import GridCounts.TieMeasurable
public import GridCounts.TieSplit
import Mathlib.Tactic

/-! # The centered change in minimum cost under an interval tilt

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The minimum on either sample is measurable on a finite window.
Adding a common constant on the window leaves both costs and the chord slope unchanged.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def rampValue (S : Set ℝ) (r a b h : ℝ) (W : ℝ → ℝ) :=
  segmentValue S 0 r (fee (rampTilt W a b h) id 0) - segmentValue S 0 r (fee W id 0) -
    2*h*(b-a)*edgeSlope W 0 r

variable {S : Set ℝ} {r : ℝ}

theorem measurable_rampValue (hf : (S ∩ Icc 0 r).Finite)
    (_h₀ : 0 ∈ S) (_hr : r ∈ S) (_hr' : 0 < r) (a b h : ℝ) :
    Measurable (rampValue S r a b h) := by
  have hm : Measurable (fun W : ℝ → ℝ => segmentValue S 0 r (fee W id 0)) := by
    refine measurable_routeMinimum (F := fun W : ℝ → ℝ => fee W id 0) hf ?_ _
    intro p _ q _ _
    unfold fee energy
    fun_prop
  have ht : Measurable (fun W : ℝ → ℝ => rampTilt W a b h) := by
    refine Measurable.of_eval fun v => ?_
    unfold rampTilt
    fun_prop
  refine ((hm.comp ht).sub hm).sub ?_
  unfold edgeSlope
  fun_prop

private theorem segment_add_height {W V : ℝ → ℝ} {c : ℝ}
    (he : ∀ z ∈ S ∩ Icc 0 r, V z = W z + c) :
    segmentValue S 0 r (fee V id 0) = segmentValue S 0 r (fee W id 0) := by
  have hf (u) (hu : u ∈ S ∩ Icc 0 r) (v) (hv : v ∈ S ∩ Icc 0 r) (_ : u < v) :
      fee V id 0 u v = fee W id 0 u v := by
    simp only [fee,energy,he _ hu,he _ hv,add_sub_add_right_eq_sub]
  unfold segmentValue
  apply congrArg sInf
  ext y
  rw [mem_routeCosts,mem_routeCosts]
  constructor <;> rintro ⟨x,j,hx,_,rfl⟩ <;> refine ⟨x,j,hx,trivial,?_⟩ <;> rw [hx.cost_eq hf]

theorem rampValue_congr (_hf : (S ∩ Icc 0 r).Finite)
    (h₀ : 0 ∈ S) (hr : r ∈ S) (hr' : 0 < r) (a b h : ℝ) (W V : ℝ → ℝ)
    (c : ℝ) (he : ∀ z ∈ S ∩ Icc 0 r, V z = W z + c) :
    rampValue S r a b h V = rampValue S r a b h W := by
  have ht (z) (hz : z ∈ S ∩ Icc 0 r) : rampTilt V a b h z = rampTilt W a b h z + c := by
    simp only [rampTilt,he _ hz,add_right_comm (W z) c]
  unfold rampValue edgeSlope
  rw [segment_add_height he,segment_add_height ht,he 0 ⟨h₀,le_rfl,hr'.le⟩,
    he r ⟨hr,hr'.le,le_rfl⟩,add_sub_add_right_eq_sub]

end OracleCount.GridCone
