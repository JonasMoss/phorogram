module
public import GridCounts.StableVisitSparseComparison
import Mathlib.Tactic

/-! # Cutting a path into uniformly short pieces

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Cut at every positive multiple of a prescribed index spacing. Any longer
piece would contain one of the removed knots, even after further cuts.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem VisitSections.periodic_cuts {ι : Type} {Y : VisitSections ι}
    {S : Set ℝ} {L : ℝ} {P : ℕ}
    (hy : Route S 0 L Y.x Y.j) (hj : ∀ i, Y.b i ≤ Y.j) (hP : 0 < P) :
    ∃ C : Finset ℝ, (C.card:ℝ) ≤ (Y.j:ℝ)/P ∧
      ∀ Z : Finset ℝ, C ⊆ Z → ∀ i, (Y.piece Z i).card ≤ P := by
  let C := (range (Y.j/P)).image fun n => Y.x ((n+1)*P)
  refine ⟨C,?_,?_⟩
  · have hc : C.card ≤ Y.j/P := card_image_le.trans (card_range _).le
    apply (le_div_iff₀ (by exact_mod_cast hP : 0 < (P:ℝ))).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hP).mp hc
  intro Z hz i
  by_contra! h
  have hn := card_pos.mp (hP.trans h)
  obtain ⟨l,r,_,_,hr,he⟩ := visitPiece.interval hy (hj i.1)
    (show (visitPiece Z Y.x (Y.a i.1) (Y.b i.1) i.2).Nonempty from hn)
  change Y.piece Z i = Finset.Icc l r at he
  rw [he,Nat.card_Icc] at h
  let n := (l/P+1)*P
  have hn' : l < n ∧ n ≤ l+P := by
    unfold n
    rw [Nat.add_mul,one_mul]
    have h₁ := Nat.mod_add_div l P
    rw [Nat.mul_comm P] at h₁
    have h₂ := Nat.mod_lt l hP
    omega
  have hnr : n ≤ r := by omega
  have hc : Y.x n ∈ C := mem_image.mpr ⟨l/P,
    mem_range.mpr ((Nat.le_div_iff_mul_le hP).mpr (hnr.trans (hr.trans (hj i.1)))),rfl⟩
  have hm : n ∈ Y.piece Z i := he.symm ▸ mem_Icc.mpr ⟨hn'.1.le,hnr⟩
  exact (mem_filter.mp hm).2.1 (hz hc)

end OracleCount.GridCone
