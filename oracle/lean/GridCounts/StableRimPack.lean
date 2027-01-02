module
public import GridCounts.StableRimSites
public import GridCounts.StableDeleteTest
import Mathlib.Tactic

/-! # Packing rival knots near the endpoints of a bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
After excluding the deletion exceptions, every remaining knot has
incoming width greater than s. Hence each endpoint interval of length s
contains at most one such knot.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def rimBins (W : ℝ → ℝ) (u s H : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (range j).filter fun i => rimContact u s H W (x i) (x (i+1))

def rimKnots (W : ℝ → ℝ) (s H : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => i+2 ≤ m ∧ ∃ a < j, x a < y (i+1) ∧ y (i+1) < x (a+1) ∧
    (y (i+1)-x a ≤ s ∨ x (a+1)-y (i+1) ≤ s) ∧
    |W (y (i+1)) - splitChord W (y (i+1)) (x a) (x (a+1))| ≤ H

theorem Route.rimKnots_le {u l r s w : ℝ} {x y : ℕ → ℝ} {j m : ℕ}
    (hx : Route (latticeSites 0 u) l r x j) (hy : Route (latticeSites 0 u) l r y m)
    (hu : 0 < u) (hs : s ≤ w) (W : ℝ → ℝ) (H v : ℝ) :
    (rimKnots W s H x j y m).card ≤
      (deleteExceptions W w v y m).card + 2*(rimBins W u s H x j).card := by
  let F (b : ℝ) := (range m).filter fun i =>
    b ≤ y (i+1) ∧ y (i+1) ≤ b+s ∧ s < y (i+1)-y i
  have hF (b : ℝ) : (F b).card ≤ 1 := by
    have h (i) (hi : i ∈ F b) (k) (hk : k ∈ F b) : ¬ i < k := by
      intro hik
      obtain ⟨hi,hl,_⟩ := mem_filter.mp hi
      obtain ⟨hk,_,hr,hw⟩ := mem_filter.mp hk
      have he := hy.mono.monotoneOn (show i+1 ≤ m from mem_range.mp hi)
        (mem_range.mp hk).le (show i+1 ≤ k from hik)
      linarith only [he,hl,hr,hw]
    exact card_le_one.mpr fun i hi k hk =>
      le_antisymm (le_of_not_gt (h k hk i hi)) (le_of_not_gt (h i hi k hk))
  let I (a : ℕ) := F (x a) ∪ F (x (a+1)-s)
  let B := rimBins W u s H x j
  have hcov : rimKnots W s H x j y m ⊆ deleteExceptions W w v y m ∪ B.biUnion I := by
    intro i hi
    obtain ⟨hi,hm,a,ha,hl,hr,he,hH⟩ := mem_filter.mp hi
    by_cases hw : y (i+1)-y i ≤ w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl hw⟩)
    have hz := hy.mem _ (mem_range.mp hi)
    have h₁ := lattice_sep 0 hu _ (hx.mem a ha.le) _ hz hl
    have h₂ := lattice_sep 0 hu _ hz _ (hx.mem _ ha) hr
    have haB : a ∈ B := mem_filter.mpr ⟨mem_range.mpr ha,y (i+1),
      ⟨hz,by linarith only [h₁],by linarith only [h₂]⟩,he,hH⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨a,haB,?_⟩)
    have hw' := hs.trans_lt (lt_of_not_ge hw)
    rcases he with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hl.le,by linarith only [he],hw'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,by linarith only [he],
      by rw [sub_add_cancel]; exact hr.le,hw'⟩)
  refine ((card_le_card hcov).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
  have hI (a : ℕ) (_ : a ∈ B) : (I a).card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (hF _) (hF _))
  exact (sum_le_sum hI).trans_eq (by rw [sum_const,smul_eq_mul,mul_comm])

end OracleCount.GridCone
