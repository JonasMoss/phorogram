module
public import GridCounts.VisitBlock
public import GridCounts.TieMinimum
public import GridCounts.TieCount
import Mathlib.Tactic

/-! # Long bins and distinct dyadic contacts

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Every bin longer than b ends in a distinct dyadic cell after
rescaling the route to the unit interval. Use both half-intervals
so that the visit estimate only needs one generation of roots.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


theorem stable_width_depth {b R : ℝ} (hb : 0 < b) (hR : b ≤ R) :
    ∃ m : ℕ, width (1+m) ≤ b/R ∧ (2:ℝ)^m ≤ R/b := by
  have hr := hb.trans_le hR
  have h : b/R ≤ 1 := (div_le_one hr).mpr hR
  obtain ⟨m,hm,hu⟩ := exists_nat_pow_near_of_lt_one (div_pos hb hr)
    h (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨m,by rw [Nat.add_comm]; exact hm.le,?_⟩
  have hu' : b/R ≤ 1/(2:ℝ)^m := by simpa only [one_div,inv_pow] using hu
  rw [div_le_div_iff₀ hr (by positivity),one_mul] at hu'
  rw [le_div_iff₀ hb,mul_comm]
  exact hu'

variable {w : Batch} {m : ℕ} {U V E : ℝ} {v : ℝ → ℝ}

theorem stable_width_cells (hu : BlockVisits w 1 0 m U) (hv : BlockVisits w 1 1 m V)
    (h : HasEnergyOn v 0 1 E) (P : Finset ℝ) (hp : ∀ y ∈ P, y ∈ Ioc (0:ℝ) 1)
    (hc : ∀ y ∈ P, VisitContact w v y) :
    ((P.image (cellOf (1+m))).card:ℝ) ≤ (1+E)*(U+V)*√((2:ℝ)^m) := by
  let Q (k : ℕ) := P.filter fun y => y ∈ Ioc (left 1 k) (right 1 k)
  let f := cellOf (1+m)
  have cover : P.image f ⊆ (Q 0).image f ∪ (Q 1).image f := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
    have hy' := hp y hy
    apply Finset.mem_union.mpr
    rcases le_or_gt y (1/2) with h'|h'
    · left
      refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,?_⟩,rfl⟩
      norm_num [left,right,width]
      exact ⟨hy'.1,h'⟩
    · right
      refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,?_⟩,rfl⟩
      norm_num [left,right,width]
      exact ⟨h',hy'.2⟩
  have hq (k) (y) (hy : y ∈ Q k) := (Finset.mem_filter.mp hy).2
  have hc' (k) (y) (hy : y ∈ Q k) := hc y (Finset.mem_filter.mp hy).1
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  refine (Nat.cast_le.mpr bound : ((P.image f).card:ℝ) ≤ _).trans ?_
  rw [Nat.cast_add,mul_add,add_mul]
  exact add_le_add (hu _ v E h (hq 0) (hc' 0)) (hv _ v E h (hq 1) (hc' 1))

theorem Route.stable_width_bound {S : Set ℝ} {x : ℕ → ℝ} {j : ℕ} {b L : ℝ}
    (hx : Route S 0 L x j) (hL : 0 < L) (hb : width (1+m) ≤ b/L)
    (hu : BlockVisits w 1 0 m U) (hv : BlockVisits w 1 1 m V)
    (h : HasEnergyOn v 0 1 E) (hc : ∀ i ≤ j, VisitContact w v (x i/L)) :
    ((longBins x j b).card:ℝ) ≤ (1+E)*(U+V)*√((2:ℝ)^m) := by
  let B := longBins x j b
  let y := fun i => x (i+1)/L
  let P := B.image y
  have hi (i) (h : i ∈ B) : i < j := Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have hy (i) (h : i ∈ B) : y i ∈ Ioc (0:ℝ) 1 := by
    have hij := hi i h
    exact ⟨div_pos (((hx.site hij.le).2.1).trans_lt (hx.inc i hij)) hL,
      (div_le_one hL).mpr (hx.site hij).2.2⟩
  have sep (i k) (hi' : i ∈ B) (hk' : k ∈ B) (hik : i < k)
      (he : cellOf (1+m) (y i) = cellOf (1+m) (y k)) : False := by
    have hx' := hx.mono.monotoneOn (hi i hi') (hi k hk').le hik
    have hlt : b < x (k+1) - x (i+1) := (Finset.mem_filter.mp hk').2.trans_le
      (sub_le_sub_left hx' _)
    have h₁ := (cellOf_mem (N := 1+m) (hy i hi').1).1
    have h₂ := (cellOf_mem (N := 1+m) (hy k hk').1).2
    rw [← he,Dyadic.right,Dyadic.left,Nat.cast_add_one,add_mul,one_mul] at h₂
    have h₃ : width (1+m) < y k - y i := by
      dsimp only [y]
      rw [← sub_div]
      exact hb.trans_lt ((div_lt_div_iff_of_pos_right hL).mpr hlt)
    unfold Dyadic.left at h₁
    linarith
  have hinj : InjOn (cellOf (1+m) ∘ y) B := by
    intro i hi' k hk' he
    exact le_antisymm (le_of_not_gt fun h' => sep k i hk' hi' h' he.symm)
      (le_of_not_gt fun h' => sep i k hi' hk' h' he)
  have hcard : (P.image (cellOf (1+m))).card = B.card := by
    rw [show P = B.image y from rfl,Finset.image_image]
    exact Finset.card_image_of_injOn hinj
  change (B.card:ℝ) ≤ _
  rw [← hcard]
  apply stable_width_cells hu hv h
  · intro z hz
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hz
    exact hy i hi'
  · intro z hz
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hz
    exact hc _ (hi i hi')

end OracleCount.GridCone
