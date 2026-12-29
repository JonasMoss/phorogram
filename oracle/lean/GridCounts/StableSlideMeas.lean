module
public import GridCounts.StableSlideSite
public import GridCounts.TieMeasurable
import Mathlib.Tactic

/-! # Measurability of the endpoint slide tests

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
There are finitely many candidate neighbors. For any fixed right
neighbor the positive outgoing width determines a unique slope, so
the slope restriction is the preimage of a measurable set.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def slideEvent (S : Set ℝ) (l r D γ p : ℝ) (V : Set ℝ) : Set ((ℝ → ℝ) × ℝ) :=
  {w | ∃ a b s, SlideSite S l r D γ w.1 p w.2 a b s ∧ s ∈ V}

variable {S : Set ℝ} {l r a b : ℝ}

private theorem measurable_slide_segment (hf : (S ∩ Icc l r).Finite) :
    Measurable (fun w : (ℝ → ℝ) × ℝ => segmentValue S l r (fee w.1 id 0)) := by
  refine measurable_routeMinimum (F := fun w : (ℝ → ℝ) × ℝ => fee w.1 id 0) hf ?_ _
  intro a _ b _ _
  unfold fee energy
  fun_prop

private theorem measurable_slide_value (hf : (S ∩ Icc l r).Finite)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r) (p : ℝ) :
    Measurable (fun w : (ℝ → ℝ) × ℝ => slideValue S l r w.1 a b p w.2) := by
  have hl := measurable_slide_segment
    (hf.subset (inter_subset_inter_right _ (Icc_subset_Icc le_rfl ha.2.2)))
  have hr := measurable_slide_segment
    (hf.subset (inter_subset_inter_right _ (Icc_subset_Icc hb.2.1 le_rfl)))
  have hv := measurable_slide_segment hf
  simp only [slideValue,slideFee]
  fun_prop

theorem measurableSet_slideFloor (hf : (S ∩ Icc l r).Finite) (γ p : ℝ) :
    MeasurableSet {w : (ℝ → ℝ) × ℝ | slideFloor S l r γ w.1 p w.2} := by
  have he : {w : (ℝ → ℝ) × ℝ | slideFloor S l r γ w.1 p w.2} =
      ⋂ a ∈ S ∩ Icc l r, ⋂ b ∈ S ∩ Icc l r,
        {w : (ℝ → ℝ) × ℝ | a < p → p < b → -γ ≤ slideValue S l r w.1 a b p w.2} := by
    ext w
    simp only [mem_iInter,mem_ofPred_eq,slideFloor]
  rw [he]
  refine MeasurableSet.biInter hf.countable fun a ha =>
    MeasurableSet.biInter hf.countable fun b hb => ?_
  exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp
    (measurableSet_le measurable_const (measurable_slide_value hf ha hb p)))

theorem measurableSet_slideEvent (hf : (S ∩ Icc l r).Finite) (D γ p : ℝ) (hD : 0 < D)
    {V : Set ℝ} (hV : MeasurableSet V) : MeasurableSet (slideEvent S l r D γ p V) := by
  let f (b : ℝ) (w : (ℝ → ℝ) × ℝ) := (w.1 b-w.2)/(b-p)
  have he : slideEvent S l r D γ p V =
      ⋃ a ∈ S ∩ Icc l r, ⋃ b ∈ S ∩ Icc l r, {w : (ℝ → ℝ) × ℝ |
        (a < p ∧ p-a ≤ D/4 ∧ D ≤ b-p ∧ b-p ≤ 4*D) ∧
        |w.2-w.1 a-(p-a)*f b w| ≤ D*(p-a) ∧ slideValue S l r w.1 a b p w.2 ≤ γ ∧
        slideFloor S l r γ w.1 p w.2 ∧ f b w ∈ V} := by
    ext w
    simp only [slideEvent,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨a,b,s,h,hs⟩
      have hs' : f b w = s := (div_eq_iff (hD.trans_le h.long).ne').mpr
        (h.slope.trans (mul_comm _ _))
      refine ⟨a,h.left,b,h.right,⟨h.before,h.short,h.long,h.upper⟩,?_,h.cost,h.lower,?_⟩
      · rw [hs']; exact h.turn
      · rwa [hs']
    · rintro ⟨a,ha,b,hb,⟨h₀,h₁,h₂,h₃⟩,ht,hc,hl,hs⟩
      exact ⟨a,b,f b w,⟨ha,hb,h₀,h₁,h₂,h₃,(mul_div_cancel₀ _ (hD.trans_le h₂).ne').symm,
        ht,hc,hl⟩,hs⟩
  rw [he]
  refine MeasurableSet.biUnion hf.countable fun a ha =>
    MeasurableSet.biUnion hf.countable fun b hb => ?_
  have hs : Measurable (f b) := by unfold f; fun_prop
  have ht : Measurable (fun w : (ℝ → ℝ) × ℝ => |w.2-w.1 a-(p-a)*f b w|) := by fun_prop
  exact (MeasurableSet.const _).inter ((measurableSet_le ht measurable_const).inter
    ((measurableSet_le (measurable_slide_value hf ha hb p) measurable_const).inter
      ((measurableSet_slideFloor hf γ p).inter (hV.preimage hs))))

end OracleCount.GridCone
