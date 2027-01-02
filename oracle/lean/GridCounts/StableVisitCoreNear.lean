module
public import GridCounts.StableVisitCore
import Mathlib.Tactic

/-! # Keeping every start far from the four extreme times

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A nearby opposite knot must lie strictly between the two extremes
of the first path. It then certifies a nonempty interior on both paths.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m N r i : ℕ} {b L D : ℝ} {I : Finset ℕ}

theorem Route.visit_outer_margin (hx : Route S 0 L x j) {n : ℕ} {z : ℝ}
    (hi : i ∈ I) (hn : n ∈ visitStarts b N r x j i)
    (hd : |z-x n| ≤ D) (hf : ∀ p ∈ visitExtremes b N r x j I, D < |z-p|) :
    ∀ w : ℝ, |z-w| ≤ D → w ∈ visitOuter b N r x j i := by
  obtain ⟨ha,hc,hl,hr⟩ := visitStarts.bounds hn
  have hj := (mem_range.mp (mem_filter.mp hn).1).le
  have h₁ := hx.mono.monotoneOn (hl.trans hj) hj hl
  have h₂ := hx.mono.monotoneOn hj (mem_range.mp (mem_filter.mp hc).1).le hr
  have h₃ := hf _ (mem_union_left _ (mem_image_of_mem _ hi))
  have h₄ := hf _ (mem_union_right _ (mem_image_of_mem _ hi))
  obtain ⟨hd,hd'⟩ := abs_le.mp hd
  intro w hw
  obtain ⟨hw,hw'⟩ := abs_le.mp hw
  constructor
  · rcases lt_abs.mp h₃ with h|h <;> linarith
  rcases lt_abs.mp h₄ with h|h <;> linarith

theorem Route.visit_core_near (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : 0 < b) {n s : ℕ} (hi : i ∈ I) (hn : n ∈ visitStarts b N r x j i)
    (hs : s ≤ m) (hd : |x n-y s| ≤ D)
    (hf : ∀ p ∈ visitExtremes b N r x j I ∪ visitExtremes b N r y m I, D < |x n-p|) :
    i ∈ visitCoreBlocks b N r x j y m I ∧ n ∈ visitCore b N r x j y m i := by
  have hz : |x n-x n| ≤ D := by simpa using (abs_nonneg _).trans hd
  have h₁ := hx.visit_outer_margin hi hn hz (fun p hp => hf p (mem_union_left _ hp))
  obtain ⟨ha,hc,_,_⟩ := visitStarts.bounds hn
  obtain ⟨hl,hr⟩ := h₁ _ hd
  have hsj : s < m := hs.lt_of_ne fun he => by
    rw [he,hy.right] at hr
    exact hr.not_ge (hx.site (mem_range.mp (mem_filter.mp hc).1).le).2.2
  have hmono : Monotone (visitBlock b N r) := by
    intro z w h
    exact Nat.div_le_div_right (Nat.add_le_add
      (Nat.floor_mono (div_le_div_of_nonneg_right h hb.le)) le_rfl)
  have he : visitBlock b N r (y s) = i := le_antisymm
    ((hmono hr.le).trans_eq (mem_filter.mp hc).2)
    ((mem_filter.mp ha).2.symm.trans_le (hmono hl.le))
  have hs' : s ∈ visitStarts b N r y m i := mem_filter.mpr ⟨mem_range.mpr hsj,he⟩
  have h₂ := hy.visit_outer_margin hi hs' hd (fun p hp => hf p (mem_union_right _ hp))
  have hnx : n ∈ visitCore b N r x j y m i := mem_filter.mpr ⟨hn,h₁ _ hz,h₂ _ hz⟩
  exact ⟨mem_filter.mpr ⟨hi,⟨n,hnx⟩,s,mem_filter.mpr ⟨hs',h₂ _ hd,h₁ _ hd⟩⟩,hnx⟩

end OracleCount.GridCone
