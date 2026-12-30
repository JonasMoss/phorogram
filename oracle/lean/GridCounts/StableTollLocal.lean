module
public import GridCounts.StableTollReturn
import Mathlib.Tactic

/-! # Local returns and the surviving large tolls

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A short subpath between reference vertices cannot have an endpoint of a
wide bin strictly inside. A surviving charge therefore excludes every
near-minimizing return across any such subpath.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r z b a C H : ℝ} {x : ℕ → ℝ} {j : ℕ}
  {F : ℝ → ℝ → ℝ}

theorem Route.widePins_outside (hx : Route S l r x j)
    (ha : UsesSite x j a) (hb : UsesSite x j b) (hw : b-a ≤ C) :
    ∀ p ∈ widePins C x j, p ≤ a ∨ b ≤ p := by
  obtain ⟨s,hs,rfl⟩ := ha
  obtain ⟨t,ht,rfl⟩ := hb
  have he (i : ℕ) (hi : i ∈ longBins x j C) : x (i+1) ≤ x s ∨ x t ≤ x i := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    have hij := mem_range.mp h₁
    by_cases hsi : s ≤ i
    · by_cases hit : i < t
      · have h₃ := hx.mono.monotoneOn hs hij.le hsi
        have h₄ := hx.mono.monotoneOn hij ht hit
        exact (h₂.not_ge ((sub_le_sub h₄ h₃).trans hw)).elim
      exact .inr (hx.mono.monotoneOn ht hij.le (le_of_not_gt hit))
    exact .inl (hx.mono.monotoneOn hij hs (lt_of_not_ge hsi))
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (he i hi).imp_left ((hx.inc i (mem_range.mp (mem_filter.mp hi).1)).le.trans ·)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact (he i hi).imp_right (·.trans (hx.inc i (mem_range.mp (mem_filter.mp hi).1)).le)

theorem Route.tollFloor_avoid (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hz : UsesSite x j z) (hb : UsesSite x j b) (hzb : z ≤ b)
    (h : H < tollFloor S l (widePins C x j) x j F z b)
    {y : ℕ → ℝ} {k : ℕ} (hy : Route S l b y k)
    (hc : pathCost F y 0 k ≤ segmentValue S l b F + H)
    (ha : UsesSite x j a) (haz : a ≤ z) (hw : b-a ≤ C) : ¬ UsesSite y k a := by
  intro hya
  exact (hx.tollFloor_gt_iff hs hz hb hzb).mp h y k hy hc
    (.inr ⟨a,ha,haz,hx.widePins_outside ha hb hw,hya⟩)

theorem Route.tollFloor_long (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hz : UsesSite x j z) (hb : UsesSite x j b) (hzb : z ≤ b)
    (h : 0 < tollFloor S l (widePins C x j) x j F z b) : C < b-l := by
  obtain ⟨i,hi,rfl⟩ := hb
  have hl : l ∈ S := hx.left ▸ hx.mem _ (Nat.zero_le _)
  have hf := hs.subset (Set.inter_subset_inter_right _
    (Set.Icc_subset_Icc le_rfl (hx.site hi).2.2))
  obtain ⟨y,k,hy,_,he⟩ := mem_routeCosts.mp
    (segment_min hf hl (hx.mem i hi) (hx.site hi).2.1 F).1
  have hlz : l ≤ z := by
    obtain ⟨t,ht,rfl⟩ := hz
    exact (hx.site ht).2.1
  exact lt_of_not_ge fun hw => hx.tollFloor_avoid hs hz ⟨i,hi,rfl⟩ hzb h hy
    (by rw [he,add_zero]) ⟨0,Nat.zero_le _,hx.left⟩ hlz hw ⟨0,Nat.zero_le _,hy.left⟩

end OracleCount.GridCone
