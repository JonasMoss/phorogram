module
public import GridCounts.StableSlideOverlap
import Mathlib.Tactic

/-! # Endpoint candidates with bounded drift relative to the bridge

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Round the outgoing slope down. Only finitely many labels are needed for each exterior trace. Their number does not enter the mass estimate.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {W : ℝ → ℝ} {l r D γ b c h p s : ℝ}

/-- Test the same drift constraint for every time shift of length at most h. -/
def slideReady (S : Set ℝ) (l r D γ b c h p : ℝ) : Set ((ℝ → ℝ) × ℝ) :=
  {w | ∃ i : ℤ, h*(slideDir D i - edgeSlope w.1 b c)^2 ≤ 1 ∧
    w ∈ slideEvent S l r D γ p (slideBand D i)}

theorem measurableSet_slideReady (hf : (S ∩ Icc l r).Finite) (hD : 0 < D) :
    MeasurableSet (slideReady S l r D γ b c h p) := by
  unfold slideReady
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have hm : Measurable (fun w : (ℝ → ℝ) × ℝ => h*(slideDir D i-edgeSlope w.1 b c)^2) := by
    unfold edgeSlope
    fun_prop
  exact (measurableSet_le hm measurable_const).inter
    (measurableSet_slideEvent hf _ _ _ hD (measurableSet_slideBand _ _))

theorem SlideSite.ready {y a d : ℝ} (hx : SlideSite S l r D γ W p y a d s)
    (hD : 0 < D) (hh : 0 < h) (hv : h*(|s-edgeSlope W b c|+D/8)^2 ≤ 1) :
    (W,y) ∈ slideReady S l r D γ b c h p := by
  let i := ⌊8*s/D⌋
  have hi : |slideDir D i-s| ≤ D/8 := slideBand_cover hD s
  refine ⟨i,?_,a,d,s,hx,hi⟩
  have h₁ : |slideDir D i-edgeSlope W b c| ≤ |s-edgeSlope W b c|+D/8 :=
    (abs_sub_le _ s _).trans (by linarith only [hi])
  exact (mul_le_mul_of_nonneg_left (by rw [← sq_abs]; gcongr) hh.le).trans hv

theorem slide_labels (hD : 0 < D) (hh : 0 < h) (v : ℝ) :
    ∃ J : Finset ℤ, ∀ i : ℤ, i ∈ J ↔ h*(slideDir D i-v)^2 ≤ 1 := by
  let a := √(1/h)
  let f := fun i : ℤ => h*(slideDir D i-v)^2 ≤ 1
  refine ⟨(Finset.Icc ⌊(v-a)*8/D⌋ ⌈(v+a)*8/D⌉).filter f,fun i => ?_⟩
  rw [mem_filter]
  refine and_iff_right_of_imp fun hi => mem_Icc.mpr ?_
  have h₁ : |slideDir D i-v| ≤ a := by
    apply le_sqrt_of_sq_le
    rw [sq_abs,le_div_iff₀' hh]
    exact hi
  unfold slideDir at h₁
  rw [abs_le] at h₁
  have h₂ : (v-a)*8/D ≤ (i:ℝ) := (div_le_iff₀ hD).mpr (by linarith)
  have h₃ : (i:ℝ) ≤ (v+a)*8/D := (le_div_iff₀ hD).mpr (by linarith)
  exact ⟨Int.cast_le.mp ((Int.floor_le _).trans h₂),Int.cast_le.mp (h₃.trans (Int.le_ceil _))⟩

end OracleCount.GridCone
