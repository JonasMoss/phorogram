module
public import GridCounts.StableOpenCount
public import GridCounts.StableReturn
public import GridCounts.StableSparseSeparation
import Mathlib.Tactic

/-! # Counting distinct returns on one near minimizer

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A positive time margin puts every returning site strictly inside a reference
bin. Thus all the sites lie in the same set of low rival knots, even when
several different tests use the same site.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem Route.visit_return_sites {S : Set ℝ} {l r H s E : ℝ} {W : ℝ → ℝ}
    {x z : ℕ → ℝ} {j n : ℕ} {T : Finset ℝ}
    (hx : Route S l r x j) (hz : Route S l r z n) (hs : 0 < s)
    (hsep : ((missedKnots z n x j).card : ℝ) ≤ (heightOff W H z n x j).card + E)
    (hT : ∀ v ∈ T, (∃ k ≤ n, z k = v) ∧ ∃ a < j, closeReturn W H s (x a) v (x (a+1))) :
    (T.card : ℝ) ≤ E := by
  have hsub : T ⊆ lowSites W H z n x j := by
    intro v hv
    obtain ⟨⟨k,hk,rfl⟩,a,ha,hl,hr,hw⟩ := hT v hv
    exact hz.lowSites_mem hx hk ha (sub_pos.mp (hs.trans_le hl))
      (sub_pos.mp (hs.trans_le hr)) hw
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((hz.lowSites_le hx W H).trans ?_)
  exact sub_le_iff_le_add'.mpr hsep

theorem stable_visit_return_sites {R A ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let L := (k:ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x z : ℕ → ℝ⦄ ⦃j n : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id 0) x j →
          turnNear S 0 (u*k) (δ*L*u) (linePath p) z n →
          ∀ ⦃s : ℝ⦄ ⦃T : Finset ℝ⦄, 0 < s →
            (∀ v ∈ T, (∃ i ≤ n, z i = v) ∧
              ∃ a < j, closeReturn (linePath p) (A/t^4) s (x a) v (x (a+1))) →
            (T.card : ℝ) ≤ ε*L*t := by
  obtain ⟨δ,hδ,h⟩ := stable_sparse_separation hR hA hε hq
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with u hu k hk hl hr
  obtain ⟨E,hE,hsep⟩ := hu k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x z j n hx hb hz s T hs hT
  exact hx.visit_return_sites hz.1 hs (hsep p hp hx hb hz) hT

end OracleCount.GridCone
