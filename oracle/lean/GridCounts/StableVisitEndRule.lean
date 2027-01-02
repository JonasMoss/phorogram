module
public import GridCounts.StableVisitRough
import Mathlib.Tactic

/-! # Testing increments after conditioning on the chord

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two endpoint values of an interior subinterval may be revealed
before testing its first and last increments. This lets us apply the
same estimate also at interior contacts with a prescribed chord.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Set

def visitTailRule (α u H : ℝ) : Prop :=
  ∀ ⦃l b c d e : ℝ⦄, l ≤ b → b ≤ d → d < e → e ≤ c →
    ∀ E : Set ((ℝ → ℝ) × ℝ × ℝ × ℝ), MeasurableSet E →
    let G := {p | (slopeTrace l b p, linePath p c-linePath p b,
      linePath p d-linePath p b, linePath p e-linePath p b) ∈ E}
    lineLaw.real {p | p ∈ G ∧ visitEnd u H (linePath p) d e} ≤ lineLaw.real G * α

variable {u H l r b c α : ℝ}

theorem measurableSet_visitEnd (u H b c : ℝ) :
    MeasurableSet {W : ℝ → ℝ | visitEnd u H W b c} := by
  by_cases h : b+u < c
  · simp only [visitEnd,h,true_and,splitChord]
    rw [ofPred_or]
    apply MeasurableSet.union <;> exact measurableSet_lt measurable_const (by fun_prop)
  simp [visitEnd,h]

theorem visitEnd_trace (hu : 0 < u) (hb : b ∈ Icc l r) (hc : c ∈ Icc l r)
    (p : Path × Path) :
    visitEnd u H (slopeTrace l r p) b c ↔ visitEnd u H (linePath p) b c := by
  unfold visitEnd
  refine and_congr_right fun h => ?_
  have ht (v) (hv : v ∈ Icc l r) : slopeTrace l r p v = linePath p v - linePath p l :=
    by simp [slopeTrace,max_eq_right hv.1,min_eq_right hv.2]
  have he (z) (hz : z ∈ Icc l r) :
      slopeTrace l r p z - splitChord (slopeTrace l r p) z b c =
        linePath p z - splitChord (linePath p) z b c := by
    rw [splitChord,ht z hz,ht b hb,ht c hc,splitChord,sub_sub_sub_cancel_right]
    ring
  rw [he (b+u) ⟨by linarith [hb.1],by linarith [hc.2]⟩,
    he (c-u) ⟨by linarith [hb.1],by linarith [hc.2]⟩]

theorem visitTailRule.side (h : visitTailRule α u H) (hu : 0 < u) :
    SideRule α (visitEnd u H) := by
  refine ⟨measurableSet_visitEnd u H,fun hb hc => visitEnd_trace hu hb hc,?_⟩
  intro l b c hl hbc E hE
  let f := fun w : (ℝ → ℝ) × ℝ × ℝ × ℝ => (w.1,w.2.1)
  exact h hl le_rfl hbc le_rfl (f ⁻¹' E) (hE.preimage (show Measurable f by unfold f; fun_prop))

theorem SideRule.either {β : ℝ} {A B : BinTest} (ha : SideRule α A) (hb : SideRule β B) :
    SideRule (α+β) (fun W b c => A W b c ∨ B W b c) := by
  refine ⟨fun b c => (ha.measurable b c).union (hb.measurable b c),
    fun h₁ h₂ p => or_congr (ha.trace h₁ h₂ p) (hb.trace h₁ h₂ p),?_⟩
  intro l b c hl hbc E hE
  rw [mul_add]
  refine le_trans ?_ (add_le_add (ha.bound hl hbc E hE) (hb.bound hl hbc E hE))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rintro p ⟨hp,h|h⟩
  · exact Or.inl ⟨hp,h⟩
  exact Or.inr ⟨hp,h⟩

end OracleCount.GridCone
