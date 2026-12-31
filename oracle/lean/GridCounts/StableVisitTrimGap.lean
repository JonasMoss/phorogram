module
public import GridCounts.StableVisitTrimSum
import Mathlib.Tactic

/-! # Removing the cap on the discarded middle counts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
If both full sections have at most C bins, the absolute difference of
their middle counts is at most C. The capped sum thus bounds the error
in the total signed difference.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visitTrim.cap {R : ℕ → ℕ → Prop} {a b c d l h r t : ℕ} {C : ℝ}
    (ht : visitTrim R a b c d l h r t) (ha : ((b-a:ℕ):ℝ) ≤ C) (hb : ((d-c:ℕ):ℝ) ≤ C) :
    |visitGapBins a b c d - (visitGapBins a l c r + visitGapBins h b t d)| ≤ C := by
  rw [ht.gap,visitGapBins]
  obtain ⟨hal,_,hhb,hcr,_,htd,_⟩ := ht
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr (show h-l ≤ b-a by omega)
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr (show t-r ≤ d-c by omega)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (h₁.trans ha),
    (sub_le_self _ (Nat.cast_nonneg _)).trans (h₂.trans hb)⟩

theorem visit_trim_sum {ι : Type} [Fintype ι] {X Y : ι → ℝ} {C H : ℝ}
    (hc : ∀ i, |X i - Y i| ≤ C) (hh : (∑ i, min C |X i - Y i|) ≤ H) :
    |(∑ i, X i) - ∑ i, Y i| ≤ H := by
  simp_rw [fun i => min_eq_right (hc i)] at hh
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans hh

end OracleCount.GridCone
