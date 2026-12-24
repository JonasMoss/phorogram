module
public import HaarRisk.Dictionary
public import GridGeneral.Risk
import Mathlib.Tactic

/-! Nested finite dictionaries indexed by the largest denominator. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

def rationalFractions (D : ℕ) : Finset ℝ :=
  (Finset.range (D+1)).biUnion fun j =>
    (Finset.Ico 1 j).image fun i : ℕ => (i:ℝ)/j

def rationalCuts (D : ℕ) := fractionCuts (rationalFractions D)

theorem rational_cut {D i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ D) (l r : ℝ) :
    l+(i:ℝ)/j*(r-l) ∈ rationalCuts D l r :=
  Finset.mem_image.mpr ⟨_,Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr ⟨hi,hij⟩,rfl⟩⟩,rfl⟩

theorem rational_interior (D : ℕ) (x : ℝ) (hx : x ∈ rationalFractions D) :
    x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hi,hij⟩ := Finset.mem_Ico.mp hi
  have hj : 0 < j := by omega
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hij)⟩

theorem rational_mono {D E : ℕ} (h : D ≤ E) : rationalFractions D ⊆ rationalFractions E := by
  intro x hx
  obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨j,Finset.range_mono (by omega : D+1 ≤ E+1) hj,he⟩

end OracleCount.HaarRisk
