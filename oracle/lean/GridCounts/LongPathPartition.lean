module
public import GridCounts.LongPath
import Mathlib.Tactic

/-! # Grid paths give partitions

For oracle/notes/ratio-one-general.md, §§1–3. Every minimizing path
from zero to one defines a partition in the half-open convention of
the occupied-bin count.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem BestPath.pathBins_partition {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ}
    (hx : BestPath S F x j) (hl : x 0 = 0) (hr : x j = 1) :
    PartitionOn (fun t => t ∈ S) (pathBins x j) := by
  constructor
  · intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have hi' := Finset.mem_range.mp hi
    exact ⟨hl.ge.trans (hx.ordered (Nat.zero_le _) hi'.le),hx.inc i hi',
      (hx.ordered hi' le_rfl).trans hr.le⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have hi' := Finset.mem_range.mp hi
    exact ⟨hx.mem i hi'.le,hx.mem _ hi'⟩
  · intro e he f hf
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hf
    rcases lt_trichotomy i k with h|rfl|h
    · exact Or.inr (Or.inl (hx.ordered h (Finset.mem_range.mp hk).le))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (hx.ordered h (Finset.mem_range.mp hi).le))
  · intro t ht
    have h : ∃ k, t < x k := ⟨j,ht.2.trans_eq hr.symm⟩
    have hk := Nat.find_spec h
    have hj : Nat.find h ≤ j := Nat.find_min' h (ht.2.trans_eq hr.symm)
    have h₀ : Nat.find h ≠ 0 := fun he => ht.1.not_gt (by rwa [he,hl] at hk)
    let i := Nat.find h - 1
    have hi : i+1 = Nat.find h := Nat.sub_add_cancel (Nat.pos_of_ne_zero h₀)
    refine ⟨(x i,x (i+1)),Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,?_,?_⟩
    · exact le_of_not_gt (Nat.find_min h (show i < Nat.find h by omega))
    · exact hi.symm ▸ hk

end OracleCount.GridCone
