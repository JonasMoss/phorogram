module
public import GridCounts.StableSparseBudget
public import GridCounts.StableSigned
import Mathlib.Tactic

/-! # Small width budget on short subsequences of signed optimizers

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose a dyadic depth to make the tail small, then a count threshold
for the remaining scales. Both choices work for all sufficiently fine
meshes and all sufficiently small prices of either sign.
-/

open Real MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_visit_skeleton_budget {R q ε : ℝ} (hR : 1 ≤ R) (hq : 0 < q) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃β : ℝ⦄, |β| ≤ h →
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath p) id (linePrice u β)) x j →
            Route S 0 (u*k) y m → (∀ i ≤ m, y i ∈ x '' Set.Iic j) →
            (m:ℝ) ≤ δ*t → markBudget t y m ≤ ε*t := by
  obtain ⟨K,_,hb⟩ := stable_sparse_budget hR (half_pos hq)
  obtain ⟨_,_,hs⟩ := stable_signed hR (half_pos hq)
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (K/(ε/2)) (show (1:ℝ) < 2 by norm_num)
  have htail : K/2^d ≤ ε/2 :=
    (div_le_iff₀ (by positivity)).mpr ((div_lt_iff₀' (half_pos hε)).mp hd).le
  refine ⟨ε/2/(2+2*(d:ℝ)),by positivity,?_⟩
  filter_upwards [hs 1 one_pos] with h hs
  filter_upwards [hs,hb,self_mem_nhdsWithin] with u hs hb hu k hk hl hr
  intro t S
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := hs k hk hl hr
  obtain ⟨F,hF,hf⟩ := hb k hk hl hr d
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp β hβ x y j m hx ox hy hsub hm
  obtain ⟨_,hr',hc⟩ := he p (fun h => hp (.inl h)) hβ hx ox
  have hn : turnNear S 0 (u*k) (1/4) (linePath p) x j :=
    ⟨hr',hc.trans (add_le_add le_rfl (min_le_right _ _))⟩
  refine (hf p (fun h => hp (.inr h)) hn hy hsub).trans ?_
  rw [div_mul_eq_mul_div] at hm
  have h₁ := (le_div_iff₀' (by positivity)).mp hm
  have h₂ := mul_le_mul_of_nonneg_right htail ht.le
  rw [div_mul_eq_mul_div] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end OracleCount.GridCone
