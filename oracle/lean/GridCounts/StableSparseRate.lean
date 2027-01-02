module
public import GridCounts.StableSparseCluster
public import GridCounts.StableSparseEnlarge
public import GridCounts.StableSparsePack
import Mathlib.Tactic

/-! # Endpoint contacts near long bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
First thin the path to control the number of selected edges. Thin it again to retain those edges and pay for their enlarged strip. Then shift only the sites in the selected bins.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_sparse_rate {R q C : ℝ} (hR : 1 ≤ R) (hq : 0 < q) (hC : 0 < C) :
    ∃ K > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let L := (k:ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      let ρ := C/(2^(172*d)*t^2)
      let sel := sparseSel (2^(126*d)/t^2) (1/t^2)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id 0) x j →
          ((rimPool hu ρ (2^(73*d)/t^4) (linePath p) (sel (routeEdges x j))).card:ℝ)
            ≤ K*L*t/2^(70*d) := by
  obtain ⟨K,hK,h⟩ := stable_sparse_pack hR (half_pos hq) zero_lt_one
  refine ⟨K,hK,?_⟩
  filter_upwards [stable_sparse_cluster hR (half_pos (half_pos hq)),
    stable_sparse_enlarge hR (half_pos (half_pos hq)) hC] with d hc he
  filter_upwards [hc,he,h (by positivity : (0:ℝ) < 2^(73*d))
    (by positivity : (0:ℕ) < 2^(70*d))] with u hc he hp hu k hk hl hr
  intro L t S ρ sel
  have hsel : ∀ E, sel E ⊆ E := fun E => filter_subset _ _
  obtain ⟨E,hE,hc'⟩ := hc k hk hl hr
  obtain ⟨F,hF,he'⟩ := he hu k hk hl hr
  obtain ⟨G,hG,hp'⟩ := hp hu k hk hl hr ρ sel hsel
  refine ⟨E ∪ F ∪ G,(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves _))) hG).trans_eq
      (add_halves _)),?_⟩
  intro p hne x j hx hb
  have hj := hc' p (fun h => hne (Or.inl (Or.inl h))) hx hb
  have hm := he' p (fun h => hne (Or.inl (Or.inr h))) hx hb _ (hsel (routeEdges x j)) hj
  rw [div_div] at hm
  have hn := hp' p (fun h => hne (Or.inr h)) hx hb
  rw [one_mul,Nat.cast_pow,Nat.cast_ofNat] at hn
  exact hn hm

end OracleCount.GridCone
