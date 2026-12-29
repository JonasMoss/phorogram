module
public import GridCounts.StableSlideFree
public import GridCounts.StableSlideMeas
import Mathlib.Tactic

/-! # Measurability of slides with unrestricted outgoing width

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The positive lower bound on the outgoing width determines the slope
from the right neighbor's height and the proposed height. The remaining
conditions involve only finitely many pairs of neighboring sites.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def freeSlideEvent (S : Set ℝ) (l r D γ p : ℝ) (V : Set ℝ) : Set ((ℝ → ℝ) × ℝ) :=
  {w | ∃ a b s, FreeSlide S l r D γ w.1 p w.2 a b s ∧ s ∈ V}

theorem measurableSet_freeSlideEvent {S : Set ℝ} {l r : ℝ} (hf : (S ∩ Icc l r).Finite)
    (D γ p : ℝ) (hD : 0 < D) {V : Set ℝ} (hV : MeasurableSet V) :
    MeasurableSet (freeSlideEvent S l r D γ p V) := by
  let f (b : ℝ) (w : (ℝ → ℝ) × ℝ) := (w.1 b-w.2)/(b-p)
  have he : freeSlideEvent S l r D γ p V =
      ⋃ a ∈ S ∩ Icc l r, ⋃ b ∈ S ∩ Icc l r, {w : (ℝ → ℝ) × ℝ |
        (a < p ∧ p-a + 3*D/4 ≤ b-p ∧ D ≤ b-p) ∧ slideValue S l r w.1 a b p w.2 ≤ γ ∧
        slideFloor S l r γ w.1 p w.2 ∧ f b w ∈ V} := by
    ext w
    simp only [freeSlideEvent,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨a,b,s,h,hs⟩
      have hs' : f b w = s := (div_eq_iff (hD.trans_le h.long).ne').mpr
        (h.slope.trans (mul_comm _ _))
      exact ⟨a,h.left,b,h.right,⟨h.before,h.gap,h.long⟩,h.cost,h.lower,hs' ▸ hs⟩
    · rintro ⟨a,ha,b,hb,⟨h₀,h₁,h₂⟩,hc,hl,hs⟩
      exact ⟨a,b,f b w,⟨ha,hb,h₀,h₁,h₂,(mul_div_cancel₀ _ (hD.trans_le h₂).ne').symm,
        hc,hl⟩,hs⟩
  rw [he]
  refine MeasurableSet.biUnion hf.countable fun a ha =>
    MeasurableSet.biUnion hf.countable fun b hb => ?_
  have hs : Measurable (f b) := by unfold f; fun_prop
  exact (MeasurableSet.const _).inter
    ((measurableSet_le (measurable_slide_value hf ha hb p) measurable_const).inter
      ((measurableSet_slideFloor hf γ p).inter (hV.preimage hs)))

end OracleCount.GridCone
