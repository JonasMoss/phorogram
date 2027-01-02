module
public import GridCounts.StableRimPath
public import GridCounts.StableRimMany
public import GridCounts.StableNearBudget
public import GridCounts.StableFar
import Mathlib.Tactic

/-! # Total number of contacts in the enlarged strip

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the observed visit counts as thresholds. The path estimate is simultaneous in the thresholds and the choice of optimum.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u r s H : ℝ} {x : ℕ → ℝ} {j : ℕ}

theorem Route.rimPool_card (hx : Route (latticeSites 0 u) 0 r x j)
    (hu : 0 < u) (s H : ℝ) (W : ℝ → ℝ) :
    (rimPool hu s H W (routeEdges x j)).card ≤ rimTotal hu s H W x j := by
  let U := fun i => rimPoints hu s H W (x (i+1)) (x (i+2))
  refine (card_le_card (show rimPool hu s H W (routeEdges x j) ⊆
      (range (j-1)).biUnion U from ?_)).trans card_biUnion_le
  intro z hz
  obtain ⟨e,he,hz⟩ := mem_biUnion.mp hz
  obtain ⟨he,hn⟩ := mem_filter.mp he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hi' := (mem_Ico.mp hi).2
  cases i with
  | zero => exact (hn hx.left).elim
  | succ i => exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hz⟩

theorem stable_rim_budget {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ B > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∀ A s : ℝ, 0 < A → 0 < s → (exp 3-1)*(32*A*√s) ≤ 1 →
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath p) id 0) x j →
            ((rimPool hu (s/t^2) (A/t^4) (linePath p) (routeEdges x j)).card:ℝ) ≤ B*t := by
  obtain ⟨K,hK,h⟩ := stable_near_budget hR (half_pos hq)
  refine ⟨30*K+1,by positivity,?_⟩
  filter_upwards [h,rimPath_rare hK (half_pos hq)] with u h h' hu k hk hl hr
  intro t S A s hA hs hsmall
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := h k hk hl hr
  let Q := rimMany hu (s/t^2) (A/t^4)
  obtain ⟨F,hF,hf⟩ := h' Q (rimMany_rule ht hu (jump_units hu rfl).1 hs hA hsmall) k hk
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx hb
  have hbudget := he p (fun h => hp (Or.inl h)) (hx.turnNear_of_best
    (sampleSites_finite _ _ _ hu) hb (by positivity))
  let N := fun i => (rimPoints hu (s/t^2) (A/t^4) (linePath p) (x (i+1)) (x (i+2))).card
  exact (Nat.cast_le.mpr (hx.rimPool_card hu _ _ _)).trans
    (hf p (fun h => hp (Or.inr h)) hx hb hbudget N (fun _ _ => le_rfl))

end OracleCount.GridCone
