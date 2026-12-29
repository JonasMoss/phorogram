module
public import GridCounts.StableSlidePair
public import GridCounts.StableSlideMeas
import Mathlib.Tactic

/-! # Measurability for a pair of sliding endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For each pair of exterior neighbors the outgoing slope is determined
by the second height. The two endpoints may coincide, since only the
outgoing width needs to be positive to recover this slope.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def pairSlideEvent (S : Set ℝ) (l r D γ p q : ℝ) (V : Set ℝ) :
    Set ((ℝ → ℝ) × ℝ × ℝ) :=
  {w | ∃ a b s, PairSlide S l r D γ w.1 p q w.2.1 w.2.2 a b s ∧ s ∈ V}

variable {S : Set ℝ} {l r a b : ℝ}

private theorem measurable_pairValue (hf : (S ∩ Icc l r).Finite)
    (ha : a ∈ S ∩ Icc l r) (hb : b ∈ S ∩ Icc l r) (p q : ℝ) :
    Measurable (fun w : (ℝ → ℝ) × ℝ × ℝ => pairValue S l r w.1 a b p q w.2.1 w.2.2) := by
  have hseg {u v : ℝ} (h : (S ∩ Icc u v).Finite) :
      Measurable (fun w : (ℝ → ℝ) × ℝ × ℝ => segmentValue S u v (fee w.1 id 0)) := by
    refine measurable_routeMinimum (F := fun w : (ℝ → ℝ) × ℝ × ℝ => fee w.1 id 0) h ?_ _
    intro x _ y _ _
    unfold fee energy
    fun_prop
  have hl := hseg (hf.subset (inter_subset_inter_right _ (Icc_subset_Icc le_rfl ha.2.2)))
  have hr := hseg (hf.subset (inter_subset_inter_right _ (Icc_subset_Icc hb.2.1 le_rfl)))
  have hv := hseg hf
  simp only [pairValue,slideFee]
  fun_prop

theorem measurableSet_pairFloor (hf : (S ∩ Icc l r).Finite) (γ p q : ℝ) :
    MeasurableSet {w : (ℝ → ℝ) × ℝ × ℝ | pairFloor S l r γ w.1 p q w.2.1 w.2.2} := by
  have he : {w : (ℝ → ℝ) × ℝ × ℝ | pairFloor S l r γ w.1 p q w.2.1 w.2.2} =
      ⋂ a ∈ S ∩ Icc l r, ⋂ b ∈ S ∩ Icc l r,
        {w : (ℝ → ℝ) × ℝ × ℝ | a < p → q < b →
          -γ ≤ pairValue S l r w.1 a b p q w.2.1 w.2.2} := by
    ext w
    simp only [mem_iInter,mem_ofPred_eq,pairFloor]
  rw [he]
  refine MeasurableSet.biInter hf.countable fun a ha =>
    MeasurableSet.biInter hf.countable fun b hb => ?_
  exact (MeasurableSet.const _).imp ((MeasurableSet.const _).imp
    (measurableSet_le measurable_const (measurable_pairValue hf ha hb p q)))

theorem measurableSet_pairSlideEvent (hf : (S ∩ Icc l r).Finite) (D γ p q : ℝ) (hD : 0 < D)
    {V : Set ℝ} (hV : MeasurableSet V) : MeasurableSet (pairSlideEvent S l r D γ p q V) := by
  let f (b : ℝ) (w : (ℝ → ℝ) × ℝ × ℝ) := (w.1 b-w.2.2)/(b-q)
  have he : pairSlideEvent S l r D γ p q V =
      ⋃ a ∈ S ∩ Icc l r, ⋃ b ∈ S ∩ Icc l r, {w : (ℝ → ℝ) × ℝ × ℝ |
        (a < p ∧ p ≤ q ∧ p-a + 3*D/4 ≤ b-q ∧ D ≤ b-q) ∧
        pairValue S l r w.1 a b p q w.2.1 w.2.2 ≤ γ ∧ f b w ∈ V} := by
    ext w
    simp only [pairSlideEvent,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨a,b,s,h,hs⟩
      have hs' : f b w = s := (div_eq_iff (hD.trans_le h.long).ne').mpr
        (h.slope.trans (mul_comm _ _))
      exact ⟨a,h.left,b,h.right,⟨h.before,h.order,h.gap,h.long⟩,h.cost,hs' ▸ hs⟩
    · rintro ⟨a,ha,b,hb,⟨h₀,h₁,h₂,h₃⟩,hc,hs⟩
      exact ⟨a,b,f b w,⟨ha,hb,h₀,h₁,h₂,h₃,(mul_div_cancel₀ _ (hD.trans_le h₃).ne').symm,
        hc⟩,hs⟩
  rw [he]
  refine MeasurableSet.biUnion hf.countable fun a ha =>
    MeasurableSet.biUnion hf.countable fun b hb => ?_
  have hs : Measurable (f b) := by unfold f; fun_prop
  exact (MeasurableSet.const _).inter
    ((measurableSet_le (measurable_pairValue hf ha hb p q) measurable_const).inter
      (hV.preimage hs))

end OracleCount.GridCone
