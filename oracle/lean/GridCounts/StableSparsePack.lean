module
public import GridCounts.StableRimCover
import Mathlib.Tactic

/-! # Gaussian packing on selected edges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A selector depends only on the set of route edges. It is fixed during
the shifts, but may vary with the mesh and the window. Only the pool
on the selected edges needs to satisfy the larger-strip budget.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_sparse_pack {R q B : ℝ} (_hR : 1 ≤ R) (hq : 0 < q) (hB : 0 < B) :
    ∃ K > (0:ℝ), ∀ {A : ℝ} {n : ℕ}, 0 < A → 0 < n →
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ,
        0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ s : ℝ,
          ∀ sel : Finset (ℝ × ℝ) → Finset (ℝ × ℝ), (∀ E, sel E ⊆ E) →
          let t := (1/u)^((1:ℝ)/5)
          let S := latticeSites 0 u
          let L := (k:ℝ)*u
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
            ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
              BestPath S (fee (linePath p) id 0) x j →
              ((rimPool hu s (((1+3*(n:ℝ))*A)/t^4) (linePath p)
                (sel (routeEdges x j))).card:ℝ) ≤ B*t →
              ((rimPool hu s (A/t^4) (linePath p) (sel (routeEdges x j))).card:ℝ) ≤ K*L*t/n := by
  obtain ⟨C,hC,h⟩ := rimSource_sum_selected hB
  let K := C/q
  have hK : 0 < K := div_pos hC hq
  refine ⟨K,hK,fun {A n} hA hn => ?_⟩
  filter_upwards [h A hA n hn] with u h hu k hk hl _ s sel hsel
  intro t S L
  let σ : RimChoice := ⟨sel,hsel⟩
  let A' := (1+3*(n:ℝ))*A
  let J := fun z => {p | rimSource hu (u*k) s (A/t^4) (A'/t^4) (B*t) z (linePath p) σ}
  let G := {p | K*L*t/n < ((activeSites k hu J p).card:ℝ)}
  have hG : lineLaw.real G ≤ q := by
    have ht : 0 < t := by unfold t; positivity
    have hL : 0 < L := zero_lt_one.trans_le hl
    have hm (z) : MeasurableSet (J z) := measurableSet_rimSource hu
      (W:=linePath) (fun _ _ => by unfold linePath; fun_prop) _ _ _ _ _ σ
    refine activeSites_tail k hu (by positivity) hm ?_
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
    refine (h hu k hk hl s σ).trans_eq ?_
    unfold L K t
    field_simp
  let Z := {p | ¬uniqueFirst S (fee (linePath p) id 0)}
  have hZ : lineLaw.real Z = 0 := by
    have hc : S.Countable := Set.countable_range _
    rw [measureReal_def,show lineLaw Z = 0 from ae_iff.mp (uniqueFirst_ae hc 0),ENNReal.toReal_zero]
  refine ⟨G ∪ Z,(measureReal_union_le _ _).trans (by rwa [hZ,add_zero]),?_⟩
  intro p hp x j hx hb hsize
  have hf : uniqueFirst S (fee (linePath p) id 0) := by
    by_contra hf
    exact hp (Or.inr hf)
  have hcount : ((activeSites k hu J p).card:ℝ) ≤ K*L*t/n :=
    le_of_not_gt fun h => hp (Or.inl h)
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hcount
  intro z hz
  have hm := rimSource_of_selected hu σ hf hx hb hsize hz
  exact Finset.mem_filter.mpr ⟨(sampleSites_finite 0 0 (u*k) hu).mem_toFinset.mpr
    ⟨hm.1.1,Ioo_subset_Icc_self hm.1.2⟩,hm⟩

end OracleCount.GridCone
