module
public import GridCounts.StableSignedBudget
public import GridCounts.StableVisitWidthCuts
import Mathlib.Tactic

/-! # Uniform width control on both samples

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For each prescribed density use the same clipping parameter for
both paths and all sufficiently small prices. The logarithmic
budget and hence the count bound precede the density.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitWidthTest (t K ρ d : ℝ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  markBudget t x j ≤ K*t ∧ (j:ℝ) - bridgeClip t d x j ≤ ρ*t/2

def visitWidthLaw (k : ℕ) (u t K ρ d a : ℝ) (p : Path × Path) : Prop :=
  ∀ ⦃β : ℝ⦄, |β| ≤ a → ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
    BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j →
      visitWidthTest t K ρ d x j

theorem stable_visit_width_law {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ ρ > (0:ℝ), ∃ d > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          visitWidthLaw k u t K ρ d a p := by
  obtain ⟨K,hK,hw⟩ := stable_signed_budget hR (half_pos hq)
  refine ⟨K,hK,?_⟩
  intro ρ hρ
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨d,hd,δ,hδ,he⟩ := stable_bridge_clip hR (show 0 < ρ/2/R by positivity) (half_pos hq)
  obtain ⟨a,hw,ha⟩ := ((hw δ hδ).and self_mem_nhdsWithin).exists
  refine ⟨d,hd,a,ha,?_⟩
  filter_upwards [hw,he,self_mem_nhdsWithin] with u hw he hu k hk hl hr t
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,h⟩ := hw k hk hl hr
  obtain ⟨F,hF,h'⟩ := he k hk hl hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp β hβ x j hx ho
  obtain ⟨hm,hn⟩ := h p (fun h => hp (.inl h)) hβ hx ho
  refine ⟨hm,(le_abs_self _).trans ((h' p (fun h => hp (.inr h)) hn d hd le_rfl).trans ?_)⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (show 0 ≤ ρ/2/R by positivity)) ht.le).trans_eq (by rw [div_mul_cancel₀ _ hR'.ne']; ring)

end OracleCount.GridCone
