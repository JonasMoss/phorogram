module
public import GridCounts.StableRefineCharge
import Mathlib.Tactic

/-! # Bounding all resolved knots introduced by refinement

For oracle/notes/ratio-one-general.md §8, zero-price stability.
The refined pieces are disjoint even when other parts of the
competitor do not refine the optimum. Every counted knot either
belongs to the shell or contributes a fixed amount to the total excess.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r s D η : ℝ} {x y : ℕ → ℝ} {j m : ℕ}
  {N : Finset ℝ} {W : ℝ → ℝ}

theorem refineCharge_total (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hy : Route S l r y m) (hs' : 0 < s) (hη : 0 < η)
    (hN : ∀ p ∈ S ∩ Ioo l r, ∀ i < j, splitBand W p D η (x i) (x (i+1)) → p ∈ N) :
    (∑ i ∈ refinedSites s D x j y m, refineCharge s D η N x j y m i) ≤
      pathCost (fee W id 0) y 0 m - segmentValue S l r (fee W id 0) := by
  let F := fun t => refineInterval (x t) (x (t+1)) y m
  let U := (Finset.range j).biUnion F
  have hsub : refinedSites s D x j y m ⊆ U := by
    intro i hi
    obtain ⟨him,_,t,ht,ha,hb',hl,hr,_⟩ := mem_refinedSites.mp hi
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr ht,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him,ha,hb',hl.le,hr⟩⟩
  have hu (i) (hi : i ∈ U) : i < m := by
    obtain ⟨t,_,hit⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp hit).1
  refine le_trans ?_ (hy.edgeExcess_bound hs _ hu)
  rw [Finset.sum_subset hsub (fun i _ hi => by simp [refineCharge,hi])]
  unfold U F
  rw [Finset.sum_biUnion (hx.refine_disjoint y m),Finset.sum_biUnion (hx.refine_disjoint y m)]
  exact Finset.sum_le_sum fun t ht =>
    refineCharge_segment hs hx hb hy hs' hη hN (Finset.mem_range.mp ht)

theorem refinedSites_card (hs : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hy : Route S l r y m) (hs' : 0 < s) (hη : 0 < η)
    (hN : ∀ p ∈ S ∩ Ioo l r, ∀ i < j, splitBand W p D η (x i) (x (i+1)) → p ∈ N) :
    ((refinedSites s D x j y m).card : ℝ) ≤ N.card +
      2*(pathCost (fee W id 0) y 0 m - segmentValue S l r (fee W id 0))/(η*s^3) := by
  let I := refinedSites s D x j y m
  let P := fun i => y i ∈ N
  have hinj : InjOn y (↑(I.filter P) : Set ℕ) := by
    refine hy.mono.injOn.mono ?_
    intro i hi
    exact (mem_refinedSites.mp (Finset.mem_filter.mp hi).1).1.le
  have hc : (I.filter P).card ≤ N.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card fun e he => by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hi).2
  have he : (∑ i ∈ I, refineCharge s D η N x j y m i) =
      ((I.filter fun i => ¬ P i).card:ℝ)*(η*s^3/2) := by
    rw [← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
    exact Finset.sum_congr rfl fun i hi => by simp [refineCharge,show i ∈ refinedSites s D x j y m
      from hi,P]
  have ht := refineCharge_total hs hx hb hy hs' hη hN
  rw [he] at ht
  change (I.card:ℝ) ≤ _
  rw [← Finset.card_filter_add_card_filter_not (s := I) P,Nat.cast_add]
  refine add_le_add (Nat.cast_le.mpr hc) ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith only [ht]

end OracleCount.GridCone
