module
public import GridCounts.StableHeightMiss
public import GridCounts.StableRefine
import Mathlib.Tactic

/-! # Near contacts as a finite set of lattice sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each knot strictly inside a rival bin is missing from the rival,
and the bin is unique. A near contact therefore rules out the
strict height discrepancy on every rival bin at this site.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

def lowSites (W : ℝ → ℝ) (h : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) : Finset ℝ :=
  ((missedKnots x j y m) \ heightOff W h x j y m).image (fun i => x (i+1))

variable {S : Set ℝ} {l r h : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m i n : ℕ}

private theorem Route.missed_strict (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i ≤ j) (hn : n < m) (hl : y n < x i) (hr : x i < y (n+1)) :
    i-1 ∈ missedKnots x j y m ∧ i-1+1 = i := by
  have hu : ¬ UsesSite y m (x i) := by
    rintro ⟨v,hv,he⟩
    rcases le_or_gt v n with h|h
    · exact hl.not_ge (he.symm.trans_le (hy.mono.monotoneOn hv hn.le h))
    · exact hr.not_ge ((hy.mono.monotoneOn (show n+1 ≤ m from hn) hv h).trans_eq he)
  have ha : i ≠ 0 := by
    rintro rfl
    exact hu ⟨0,Nat.zero_le _,hy.left.trans hx.left.symm⟩
  have hb : i ≠ j := by
    rintro rfl
    exact hu ⟨m,le_rfl,hy.right.trans hx.right.symm⟩
  have heq : i-1+1 = i := by omega
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by rw [heq]; exact hu⟩,heq⟩

theorem Route.lowSites_mem (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i ≤ j) (hn : n < m) (hl : y n < x i) (hr : x i < y (n+1))
    (hw : |W (x i) - splitChord W (x i) (y n) (y (n+1))| ≤ h) :
    x i ∈ lowSites W h x j y m := by
  obtain ⟨hm,he⟩ := hx.missed_strict hy hi hn hl hr
  refine mem_image.mpr ⟨i-1,mem_sdiff.mpr ⟨hm,?_⟩,congrArg x he⟩
  intro hh
  obtain ⟨_,v,hv,h₁,h₂,h₃⟩ := mem_filter.mp hh
  rw [he] at h₁ h₂ h₃
  obtain rfl := hy.refine_unique hn hv hl.le hr h₁.le h₂
  exact h₃.not_ge hw

theorem Route.heightOff_sub (hx : Route S l r x j) (hy : Route S l r y m)
    (W : ℝ → ℝ) (h : ℝ) : heightOff W h x j y m ⊆ missedKnots x j y m := by
  intro i hi
  obtain ⟨hi,n,hn,hl,hr,_⟩ := mem_filter.mp hi
  have hij := mem_range.mp hi
  exact (hx.missed_strict hy (by omega) hn hl hr).1

end OracleCount.GridCone
