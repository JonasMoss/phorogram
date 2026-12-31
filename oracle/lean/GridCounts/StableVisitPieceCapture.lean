module
public import GridCounts.StableVisitLayoutSpan
public import GridCounts.StableVisitRegion
import Mathlib.Tactic

/-! # Capturing the opposite knots between two surviving starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The common block, both open anchor spans and the interval between
cuts all contain the closed interval between two starts of a piece.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {A : VisitLayout k} {u : ℝ} {X Y : VisitSections ↥A.blocks}

theorem VisitLayout.inner_lt
    (hX : ∀ i, visitInner A u X.x X.j i = Finset.Icc (X.a i) (X.b i))
    (ha : ∀ i, X.a i ≤ X.b i) : ∀ i, X.b i < X.j := by
  intro i
  have hb : X.b i ∈ visitInner A u X.x X.j i := by
    rw [hX]
    exact mem_Icc.mpr ⟨ha i,le_rfl⟩
  exact mem_range.mp (mem_filter.mp hb).1

theorem VisitLayout.piece_capture
    (hX : ∀ i, visitInner A u X.x X.j i = Finset.Icc (X.a i) (X.b i))
    (hY : ∀ i, visitInner A u Y.x Y.j i = Finset.Icc (Y.a i) (Y.b i))
    (hb : 0 < A.b) (hy : Route (latticeSites 0 u) 0 (u*k) Y.x Y.j) (hu : 0 < u)
    (Z : Finset ℝ) :
    ∀ s : ↥A.blocks × VisitRegion Z, ∀ i ∈ X.piece Z s, ∀ i' ∈ X.piece Z s,
      ∀ n ≤ Y.j, X.x i ≤ Y.x n → Y.x n ≤ X.x i' → n ∈ Y.piece Z s := by
  intro s i hi i' hi' n hn hl hr
  obtain ⟨hi,_,he⟩ := mem_filter.mp hi
  obtain ⟨hi',hz,he'⟩ := mem_filter.mp hi'
  obtain ⟨hnz,hen⟩ := visitRegion.between hl hr hz (he.trans he'.symm)
  refine mem_filter.mpr ⟨?_,hnz,hen.trans he⟩
  rw [← hX] at hi hi'
  rw [← hY]
  obtain ⟨_,hi,h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨_,hi',h₃,h₄⟩ := mem_filter.mp hi'
  have hend : visitTime u (A.c s.1) ≤ u*k :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (A.c s.1).isLt) hu.le
  have hnj : n < Y.j := lt_of_le_of_ne hn (fun h =>
    (hr.trans_lt (h₃.2.trans_le hend)).ne ((congrArg Y.x h).trans hy.right))
  have hm : Monotone (visitBlock A.b A.N A.r) :=
    fun _ _ h => Nat.div_le_div_right (Nat.add_le_add_right
      (Nat.floor_mono (div_le_div_of_nonneg_right h hb.le)) _)
  exact mem_filter.mpr ⟨mem_range.mpr hnj,le_antisymm ((hm hr).trans_eq hi')
    (hi.symm.trans_le (hm hl)),⟨h₁.1.trans_le hl,hr.trans_lt h₃.2⟩,
    ⟨h₂.1.trans_le hl,hr.trans_lt h₄.2⟩⟩

end OracleCount.GridCone
