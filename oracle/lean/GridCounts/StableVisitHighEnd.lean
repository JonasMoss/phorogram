module
public import GridCounts.StableVisitSparseComparison
import Mathlib.Tactic

/-! # Opposite knots above a fixed absolute gap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Inside a pair of ends without meetings, each rival vertex in the
reference span lies in an open edge, with at most two exceptions.
The meeting test and the height test can use different samples.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} {X Y : VisitSections ι} {Z : Finset ℝ} {i : ι × VisitRegion Z}
    {U V : Finset ℕ} {W W' : ℝ → ℝ} {B L : ℝ} {S : Set ℝ}

def visitHigh (W : ℝ → ℝ) (B : ℝ) (X Y : VisitSections ι) (U V : Finset ℕ) : Finset ℕ :=
  V.filter fun n => ∃ a ∈ U, a+1 ∈ U ∧ X.x a < Y.x n ∧ Y.x n < X.x (a+1) ∧
    B < |W (Y.x n) - splitChord W (Y.x n) (X.x a) (X.x (a+1))|

def visitInnerEnd (X Y : VisitSections ι) (U V : Finset ℕ) : Finset ℕ :=
  V.filter fun n => ∃ l ∈ U, ∃ r ∈ U, X.x l ≤ Y.x n ∧ Y.x n ≤ X.x r

theorem visit_inner_high (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (hj : X.b i.1 ≤ X.j) (hm : Y.b i.1 ≤ Y.j)
    (hu : U ⊆ X.piece Z i) (hv : V ⊆ Y.piece Z i)
    (hfree : visitFreeEnd W' X.x Y.x X.j Y.j U V) :
    ((visitInnerEnd X Y U V).card:ℝ) ≤ ((visitHigh W B X Y U V).card:ℝ) +
      (visitReturns W B 0 X Y Z i).card + 2 := by
  obtain ⟨_,_,a,b,c,d,hab,_,rfl,rfl,hfree⟩ := hfree
  let E := (Icc c d).filter fun n => Y.x n = X.x b
  have hE : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro n hn m hm'
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨hm',he'⟩ := mem_filter.mp hm'
    exact hy.mono.injOn (Y.piece_le hm (hv hn)) (Y.piece_le hm (hv hm')) (he.trans he'.symm)
  let H := visitHigh W B X Y (Icc a b) (Icc c d)
  let R := visitReturns W B 0 X Y Z i
  have sub : visitInnerEnd X Y (Icc a b) (Icc c d) ⊆ insert d (E ∪ (H ∪ R)) := by
    intro n hn
    obtain ⟨hn,l,hl,r,hr,h₁,h₂⟩ := mem_filter.mp hn
    rcases (mem_Icc.mp hn).2.eq_or_lt with rfl | hnd
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    have hb : Y.x n ≤ X.x b := h₂.trans (hx.mono.monotoneOn
      (X.piece_le hj (hu hr)) (X.piece_le hj (hu (mem_Icc.mpr ⟨hab,le_rfl⟩))) (mem_Icc.mp hr).2)
    rcases hb.eq_or_lt with he | hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,he⟩)
    apply mem_union_right
    let A := (Icc a b).filter fun t => X.x t ≤ Y.x n
    have hA : A.Nonempty := ⟨l,mem_filter.mpr ⟨hl,h₁⟩⟩
    let t := A.max' hA
    obtain ⟨ht,ht'⟩ := mem_filter.mp (show t ∈ A from max'_mem A hA)
    have htb : t < b := (mem_Icc.mp ht).2.lt_of_ne fun he => by
      rw [he] at ht'
      exact hb.not_ge ht'
    have ht₁ : t+1 ∈ Icc a b := mem_Icc.mpr ⟨(mem_Icc.mp ht).1.trans (Nat.le_succ _),htb⟩
    have hlo : X.x t < Y.x n := ht'.lt_of_ne fun he =>
      hfree t (mem_Icc.mp ht).1 htb n (mem_Icc.mp hn).1 hnd (.inl he)
    have hhi : Y.x n < X.x (t+1) := lt_of_not_ge fun h =>
      (Nat.lt_succ_self t).not_ge (le_max' A _ (mem_filter.mpr ⟨ht₁,h⟩))
    rcases lt_or_ge B |W (Y.x n) - splitChord W (Y.x n) (X.x t) (X.x (t+1))| with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,t,ht,ht₁,hlo,hhi,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hv hn,t,hu ht,hu ht₁,hlo,hhi,
      sub_nonneg.mpr hlo.le,sub_nonneg.mpr hhi.le,hh⟩)
  have h : (visitInnerEnd X Y (Icc a b) (Icc c d)).card ≤ H.card + R.card + 2 := by
    have h₀ := card_le_card sub
    have h₁ := card_insert_le d (E ∪ (H ∪ R))
    have h₂ := card_union_le E (H ∪ R)
    have h₃ := card_union_le H R
    omega
  exact_mod_cast h

end OracleCount.GridCone
