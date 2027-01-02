module
public import GridCounts.StableVisitCoreNear
public import GridCounts.StableVisitCoreSum
public import GridCounts.StableVisitNearPack
import Mathlib.Tactic

/-! # The cost of dropping the starts outside the common interior

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use domination with an empty set of selected knots for the far starts.
The others cost at most two cells per extreme and one clipping error.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r i : ℕ} {b L D : ℝ} {I : Finset ℕ}

theorem visitExtremes_card (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (I : Finset ℕ) :
    (visitExtremes b N r x j I).card ≤ 2*I.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem visitDomination.core_loss {d C e : ℝ} (h : visitDomination y m x j D C e)
    (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : 0 < b) (hD : 0 < D) (hd : 0 < d) (t : ℝ) (N r : ℕ) (I : Finset ℕ) :
    let J := visitCoreBlocks b N r x j y m I
    ((visitCoreLost b N r x j y m I J).card:ℝ) ≤
      e + ((j:ℝ)-bridgeClip t d x j) + (1+2*D*t^2/d)*(8*(I.card:ℝ)) := by
  intro J
  let V := visitCoreLost b N r x j y m I J
  let U := visitExtremes b N r x j I ∪ visitExtremes b N r y m I
  let F := V.filter fun n => ∀ z ∈ U, D < |x n-z|
  have hf : (F.card:ℝ) ≤ e := by
    have ha : (F.card:ℝ) ≤ e + C*(∅ : Finset ℕ).card := by
      refine h F ∅ ((filter_subset _ _).trans (filter_subset _ _)) ?_
      intro n hn s hs he
      obtain ⟨hv,hu⟩ := mem_filter.mp hn
      obtain ⟨hj,hi,hc⟩ := mem_filter.mp hv
      exact (hc (hx.visit_core_near hy hb hi (mem_filter.mpr ⟨hj,rfl⟩) hs he hu)).elim
    simpa using ha
  have hp : ((V \ F).card:ℝ) ≤ (j:ℝ)-bridgeClip t d x j + (1+2*D*t^2/d)*(2*(U.card:ℝ)) := by
    apply hx.visit_near_pack hD hd t (sdiff_subset.trans (filter_subset _ _))
    intro n hn
    obtain ⟨hv,hf⟩ := mem_sdiff.mp hn
    by_contra! hh
    exact hf (mem_filter.mpr ⟨hv,hh⟩)
  have hc : 2*(U.card:ℝ) ≤ 8*(I.card:ℝ) := by
    have hu : U.card ≤ 2*I.card + 2*I.card :=
      (card_union_le _ _).trans (Nat.add_le_add (visitExtremes_card ..) (visitExtremes_card ..))
    exact_mod_cast (show 2*U.card ≤ 8*I.card by omega)
  have hv : ((V \ F).card:ℝ) + F.card = V.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show F ⊆ V from filter_subset _ _)
  change (V.card:ℝ) ≤ _
  linarith only [hf,hp,hv,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1+2*D*t^2/d)]

end OracleCount.GridCone
