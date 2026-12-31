module
public import GridCounts.StableVisitSparseComparison
import Mathlib.Tactic

/-! # Retaining the selected vertices after more cuts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Every selected vertex falls in exactly one refined piece unless its
time is one of the new cuts. Distinct losses use distinct cut times.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type} [Fintype ι] {X : VisitSections ι} {S : Set ℝ} {L : ℝ} {Z Z' : Finset ℝ}

theorem VisitSections.refine_mass_sdiff
    (hx : Route S 0 L X.x X.j) (hj : ∀ i, X.b i ≤ X.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (X.a i) (X.b i)) (Finset.Icc (X.a l) (X.b l))))
    (Z' : Finset ℝ) (U : ι × VisitRegion Z → Finset ℕ) (hu : ∀ i, U i ⊆ X.piece Z i) :
    let U' (j : ι × VisitRegion Z') := X.piece Z' j ∩ univ.biUnion U
    (∑ j, ((U' j).card:ℝ)) ≤ ∑ i, ((U i).card:ℝ) ∧
    (∑ i, ((U i).card:ℝ)) ≤ (∑ j, ((U' j).card:ℝ)) + (Z' \ Z).card := by
  intro U'
  let A := univ.biUnion U
  let B := univ.biUnion U'
  have ha : (A.card:ℝ) = ∑ i, ((U i).card:ℝ) := by
    rw [show A.card = ∑ i, (U i).card from
      card_biUnion (fun i _ l _ h => (X.piece_disjoint hd Z h).mono (hu i) (hu l)),Nat.cast_sum]
  have hb : (B.card:ℝ) = ∑ j, ((U' j).card:ℝ) := by
    rw [show B.card = ∑ j, (U' j).card from card_biUnion
      (fun i _ l _ h => (X.piece_disjoint hd Z' h).mono inter_subset_left inter_subset_left),
      Nat.cast_sum]
  have hsub : B ⊆ A := by
    intro n hn
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hn
    exact (mem_inter.mp hj).2
  have hmiss {n} (hn : n ∈ A \ B) : n ≤ X.j ∧ X.x n ∈ Z' \ Z := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hn
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h₁
    obtain ⟨hk,hz,_⟩ := mem_filter.mp (hu i hi)
    refine ⟨(mem_Icc.mp hk).2.trans (hj i.1),mem_sdiff.mpr ⟨?_,hz⟩⟩
    by_contra hn'
    exact h₂ (mem_biUnion.mpr ⟨(i.1,visitRegion Z' (X.x n)),mem_univ _,
      mem_inter.mpr ⟨mem_filter.mpr ⟨hk,hn',rfl⟩,h₁⟩⟩)
  have hc : (A \ B).card ≤ (Z' \ Z).card := card_le_card_of_injOn X.x
    (fun _ hn => (hmiss hn).2) (fun _ hn _ hm => hx.mono.injOn (hmiss hn).1 (hmiss hm).1)
  rw [← ha,← hb]
  refine ⟨Nat.cast_le.mpr (card_le_card hsub),?_⟩
  exact_mod_cast (show A.card ≤ B.card + (Z' \ Z).card by
    have := card_sdiff_add_card_eq_card hsub
    omega)

theorem VisitSections.refine_mass
    (hx : Route S 0 L X.x X.j) (hj : ∀ i, X.b i ≤ X.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (X.a i) (X.b i)) (Finset.Icc (X.a l) (X.b l))))
    (hz : Z ⊆ Z') (U : ι × VisitRegion Z → Finset ℕ) (hu : ∀ i, U i ⊆ X.piece Z i) :
    let U' (j : ι × VisitRegion Z') := X.piece Z' j ∩ univ.biUnion U
    (∑ j, ((U' j).card:ℝ)) ≤ ∑ i, ((U i).card:ℝ) ∧
    (∑ i, ((U i).card:ℝ)) ≤ (∑ j, ((U' j).card:ℝ)) + Z'.card := by
  obtain ⟨hl,hr⟩ := X.refine_mass_sdiff hx hj hd Z' U hu
  have h := card_sdiff_add_card_eq_card hz
  exact ⟨hl,hr.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩

end OracleCount.GridCone
