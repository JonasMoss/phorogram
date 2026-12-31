module
public import GridCounts.StableSparseScale
public import GridCounts.StableSparseEdges
import Mathlib.Tactic

/-! # The enlarged strip on sparse edge sets

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Retain the two endpoints of every selected edge. They remain consecutive after thinning. The event works for every selection of at most six times the prescribed number of edges.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem rimPool_mono_edges {u : ℝ} {E F : Finset (ℝ × ℝ)} (hu : 0 < u)
    (s H : ℝ) (W : ℝ → ℝ) (he : E ⊆ F) :
    rimPool hu s H W E ⊆ rimPool hu s H W F := by
  intro z hz
  obtain ⟨e,he',hz⟩ := mem_biUnion.mp hz
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he'
  exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he h₁,h₂⟩,hz⟩

theorem stable_sparse_enlarge {R q C : ℝ} (hR : 1 ≤ R) (hq : 0 < q) (hC : 0 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      let H := ((1+3*(2:ℝ)^(70*d))*2^(73*d))/t^4
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id 0) x j →
          ∀ F ⊆ routeEdges x j, (F.card:ℝ) ≤ 6*t/2^(62*d) →
          ((rimPool hu (C/2^(172*d)/t^2) H (linePath p) F).card:ℝ) ≤ t := by
  obtain ⟨K,hK,h⟩ := stable_sparse_pool hR hq
  filter_upwards [sparse_batch_scale hC,
    sparse_cost_step hK (by norm_num : (0:ℝ) < 15) zero_lt_one 62] with d hb hd
  filter_upwards [h (62*d) 15 (by norm_num),
    stable_large_scale.eventually_ge_atTop (2^(62*d))] with u h ht hu k hk hl hr
  intro t S H
  change 2^(62*d) ≤ t at ht
  have ht' : 0 < t := by unfold t; positivity
  let P := (2:ℕ)^(58*d)
  have hp : (P:ℝ) = 2^(58*d) := by unfold P; push_cast; rfl
  obtain ⟨E,hE,he⟩ := h hu k hk hl hr ((1+3*2^(70*d))*2^(73*d)) (C/2^(172*d))
    (by positivity) (by positivity) P (by unfold P; positivity) (by rwa [hp])
  refine ⟨E,hE,?_⟩
  intro p hp' x j hx ho F hF hcard
  obtain ⟨y,m,hy,hxy,hm,hsub⟩ := hx.sparse_edges hF
  have hm' : (m:ℝ) ≤ 15*t/2^(62*d) := by
    have h₁ : (1:ℝ) ≤ t/2^(62*d) := (one_le_div (by positivity)).mpr ht
    have h₂ : (m:ℝ) ≤ 2*F.card+3 := by exact_mod_cast hm
    rw [mul_div_assoc] at hcard ⊢
    linarith only [h₁,h₂,hcard]
  refine (Nat.cast_le.mpr (card_le_card (rimPool_mono_edges hu _ _ _ hsub))).trans
    ((he p hp' hx ho hy hxy hm').trans ?_)
  rw [hp,div_le_iff₀ (by positivity)]
  have ha : (2:ℝ)^d * 2^(58*d) ≤ 2^(62*d) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [mul_le_mul_of_nonneg_left ha ht'.le,
    mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2^(58*d)*t)]

end OracleCount.GridCone
