module
public import GridCounts.StableVisitOffset
import Mathlib.Tactic

/-! # A shared offset for nested families of blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A boundary cell at any multiple of the initial length is also a
boundary cell at the initial length. Choose the offset once.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem visitBoundary_mono {N P : ℕ} (hN : 0 < N) (hP : 0 < P) (hd : N ∣ P)
    (b : ℝ) (r : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    visitBoundary b P r x j ⊆ visitBoundary b N r x j := by
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  let z := ⌊x i/b⌋₊+r
  change z%N = 0 ∨ z%N = N-1
  rcases h with h|h
  · exact .inl (Nat.mod_eq_zero_of_dvd (hd.trans (Nat.dvd_of_mod_eq_zero h)))
  right
  have hz : (z+1)%P = 0 := by
    change z%P = P-1 at h
    rw [Nat.add_mod, h, Nat.add_mod_mod, Nat.sub_add_cancel hP, Nat.mod_self]
  have hn : (z+1)%N = 0 := Nat.mod_eq_zero_of_dvd (hd.trans (Nat.dvd_of_mod_eq_zero hz))
  rw [Nat.add_mod, Nat.add_mod_mod] at hn
  have hlt := Nat.mod_lt z hN
  by_contra ha
  rw [Nat.mod_eq_of_lt (by omega : z%N+1 < N)] at hn
  omega

theorem visit_nested_offset {N j m : ℕ} {J e t : ℝ} (b : ℝ) (x y : ℕ → ℝ)
    (hN : 0 < N) (ht : 0 < t) (hn : 4*J ≤ (N:ℝ)*e)
    (hj : (j:ℝ) ≤ J*t) (hm : (m:ℝ) ≤ J*t) :
    ∃ r < N, ∀ P : ℕ, 0 < P → N ∣ P →
      ((visitBoundary b P r x j).card:ℝ) + (visitBoundary b P r y m).card ≤ e*t := by
  obtain ⟨r,hr,hbd⟩ := visit_offset_pair b x j y m hN
  refine ⟨r,hr,fun P hp hd => ?_⟩
  refine (add_le_add (Nat.cast_le.mpr (card_le_card (visitBoundary_mono hN hp hd b r x j)))
    (Nat.cast_le.mpr (card_le_card (visitBoundary_mono hN hp hd b r y m)))).trans ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hN)
  have h' := Nat.cast_le (α:=ℝ) |>.mpr hbd
  push_cast at h'
  linarith only [h',hj,hm,mul_le_mul_of_nonneg_right hn ht.le]

end OracleCount.GridCone
