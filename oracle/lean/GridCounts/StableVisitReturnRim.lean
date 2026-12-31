module
public import GridCounts.StableVisitReturns
public import GridCounts.StableRimRate
import Mathlib.Tactic

/-! # Returns near reference endpoints on disjoint pieces

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Increasing the time margin can only discard a rival knot at a lattice
site in the reference rim. Disjoint pieces and strict time order let
us charge each such site at most once across all pieces.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem visit_returns_rim {ι : Type} [Fintype ι] {X Y : VisitSections ι} {k : ℕ} {u : ℝ}
    (hx : Route (latticeSites 0 u) 0 (u*k) X.x X.j)
    (hy : Route (latticeSites 0 u) 0 (u*k) Y.x Y.j)
    (hj : ∀ i, X.b i ≤ X.j) (hm : ∀ i, Y.b i ≤ Y.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (Y.a i) (Y.b i))
      (Finset.Icc (Y.a l) (Y.b l))))
    (hu : 0 < u) (Z : Finset ℝ) (W : ℝ → ℝ) (H s : ℝ) :
    ∑ i, ((visitReturns W H 0 X Y Z i).card:ℝ) ≤
      (rimAll hu s H W X.x X.j).card + ∑ i, ((visitReturns W H s X Y Z i).card:ℝ) := by
  let U (i : ι × VisitRegion Z) := visitReturns W H 0 X Y Z i \ visitReturns W H s X Y Z i
  have hsub (i) : U i ⊆ Y.piece Z i :=
    fun _ hn => (mem_filter.mp (mem_sdiff.mp hn).1).1
  have hd' : Pairwise (fun i l => Disjoint (U i) (U l)) :=
    fun i l h => (Y.piece_disjoint hd Z h).mono (hsub i) (hsub l)
  have hle {n} (hn : n ∈ univ.biUnion U) : n ≤ Y.j := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
    exact Y.piece_le (hm i.1) (hsub i hi)
  have hc : (univ.biUnion U).card ≤ (rimAll hu s H W X.x X.j).card := by
    refine card_le_card_of_injOn Y.x ?_ (fun _ hn _ hn' => hy.mono.injOn (hle hn) (hle hn'))
    intro n hn
    have hz := hy.mem _ (hle hn)
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
    obtain ⟨h₀,hn'⟩ := mem_sdiff.mp hi
    obtain ⟨hn,a,ha,ha',hl,hr,_,_,hw⟩ := mem_filter.mp h₀
    have haj : a < X.j := X.piece_le (hj i.1) ha'
    have h₁ := lattice_sep 0 hu _ (hx.mem a haj.le) _ hz hl
    have h₂ := lattice_sep 0 hu _ hz _ (hx.mem _ haj) hr
    have he : Y.x n-X.x a ≤ s ∨ X.x (a+1)-Y.x n ≤ s := by
      by_contra! hh
      exact hn' (mem_filter.mpr ⟨hn,a,ha,ha',hl,hr,hh.1.le,hh.2.le,hw⟩)
    exact mem_biUnion.mpr ⟨a,mem_range.mpr haj,mem_filter.mpr ⟨mem_filter.mpr
      ⟨(sampleSites_finite _ _ _ hu).mem_toFinset.mpr
        ⟨hz,by linarith only [h₁],by linarith only [h₂]⟩,he⟩,hw⟩⟩
  rw [card_biUnion (fun i _ l _ h => hd' h)] at hc
  have hcast := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_sum] at hcast
  refine le_trans ?_ (add_le_add_left hcast _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hcov : visitReturns W H 0 X Y Z i ⊆ U i ∪ visitReturns W H s X Y Z i := by
    intro n hn
    by_cases hs : n ∈ visitReturns W H s X Y Z i
    · exact mem_union_right _ hs
    exact mem_union_left _ (mem_sdiff.mpr ⟨hn,hs⟩)
  exact_mod_cast (card_le_card hcov).trans (card_union_le _ _)

theorem stable_visit_return_rim {R A ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ s > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
            BestPath S (fee (linePath p) id 0) x j →
            ((rimAll hu (s/t^2) (A/t^4) (linePath p) x j).card:ℝ) ≤ ε*L*t := by
  obtain ⟨K,hK,h⟩ := stable_rim_rate hR hq
  have hF := mul_pos rimFactor_pos hA
  have hKA := mul_pos hK hA
  let d := min (1/(rimFactor*A)) (ε/(K*A))
  have hd : 0 < d := lt_min (div_pos one_pos hF) (div_pos hε hKA)
  have h₁ : rimFactor*A*√(d^2) ≤ 1 := by
    rw [sqrt_sq hd.le]
    exact (le_div_iff₀' hF).mp (min_le_left _ _)
  have h₂ : K*A*√(d^2) ≤ ε := by
    rw [sqrt_sq hd.le]
    exact (le_div_iff₀' hKA).mp (min_le_right _ _)
  have hs := pow_pos hd 2
  refine ⟨d^2,hs,?_⟩
  filter_upwards [h hA hs h₁] with u h hu k hk hl hr
  intro t S L
  obtain ⟨E,hE,he⟩ := h hu k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp x j hx hb
  have hL : 0 < L := zero_lt_one.trans_le hl
  have ht : 0 < t := by unfold t; positivity
  exact (he p hp hx hb).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hL.le) ht.le)

end OracleCount.GridCone
