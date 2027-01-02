module
public import GridCounts.WindowChainBins
import Mathlib.Tactic

/-! # Summing the possible first bin labels

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). For fixed left
end and length the probabilities of the first count sum to at most one.
Only the number of distinct starts and lengths enter the prefactor.
-/

open MeasureTheory ProbabilityTheory Real Filter Asymptotics Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

namespace ChainBins
variable {α : Type} [Fintype α] {μ : Measure ℝ} {n : ℕ} {L T m S : ℝ}
  (g : ChainBins α μ n L T m S)

def starts := (Finset.univ.image g.left).card

theorem first_labels (hL : 0 < L) (P : Measure Batch) [IsProbabilityMeasure P] :
    ∑ a, P.real (g.hitEvent a) ≤ (g.starts : ℝ) * ⌊L*S⌋₊ := by
  let key := fun a => (g.left a, g.cells a - 1)
  let pairs := Finset.univ.image g.left ×ˢ Finset.range ⌊L*S⌋₊
  have hm (a) (_ : a ∈ Finset.univ) : key a ∈ pairs := by
    have ha : g.cells a ≤ ⌊L*S⌋₊ := Nat.le_floor ((div_le_iff₀' hL).mp (g.bounded a))
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_range.mpr ((Nat.sub_lt (g.pos a) Nat.one_pos).trans_le ha)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _p ∈ pairs, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      have hd : PairwiseDisjoint (↑(Finset.univ.filter fun a => key a = p) : Set α)
          g.hitEvent := by
        intro a ha b hb hne
        have he := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
        have hl : g.left a = g.left b := congrArg Prod.fst he
        have hj : g.cells a - 1 = g.cells b - 1 := congrArg Prod.snd he
        obtain ⟨hr,hin⟩ := g.same a b hl (by have := g.pos a; have := g.pos b; omega)
        have hi : g.region a = g.region b := by rw [region,region,hl,hr]
        refine disjoint_left.mpr fun w hw hw' => hne (hin ?_)
        exact Eq.trans (Eq.symm hw) ((congrArg (fun I => countIn I w) hi).trans hw')
      rw [← measureReal_biUnion_finset hd (fun _ _ =>
        measurable_countIn measurableSet_Ioc (measurableSet_singleton _))]
      exact measureReal_le_one
    _ = _ := by simp [pairs,starts]

end ChainBins
end OracleCount.GridCone
