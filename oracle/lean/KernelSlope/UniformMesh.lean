module
public import Count.Mixture
import Mathlib.Tactic

/-! # From pointwise slope bounds to a uniform bound

For oracle/notes/ratio-one-general.md, §1. Test the centered slope
on the n+1 points i/n, then use its deterministic derivative bound.
No measurability of the supremum is needed.
-/

open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope

theorem slope_mesh {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i : Fin (n+1), |x-(i.val:ℝ)/n| ≤ 1/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 := mul_nonneg hx.1 hn'.le
  have h1 := mul_le_of_le_one_left hn'.le hx.2
  have hi : ⌊x*n⌋₊ ≤ n := by exact_mod_cast (Nat.floor_le h0).trans h1
  refine ⟨⟨_,Nat.lt_succ_of_le hi⟩,?_⟩
  change |x-(⌊x*n⌋₊:ℝ)/n| ≤ 1/(n:ℝ)
  rw [sub_div' hn'.ne',abs_div,abs_of_pos hn',div_le_div_iff_of_pos_right hn',
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le h0))]
  linarith [Nat.lt_floor_add_one (x*n)]

theorem slope_mesh_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ε D p : ℝ} {u : Ω → ℝ → ℝ}
    (hn : 0 < n) (hd : 0 ≤ D) (hw : D*(1/(n:ℝ)) ≤ ε/2)
    (hl : ∀ z x y, |u z x-u z y| ≤ D*|x-y|)
    (hm : ∀ x, Measurable fun z => u z x)
    (ht : ∀ x, P.real {z | ε/2 < |u z x|} ≤ p) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ P.real bad ≤ (n+1:ℝ)*p ∧
      ∀ z ∉ bad, ∀ x ∈ Icc (0:ℝ) 1, |u z x| ≤ ε := by
  let A (i : Fin (n+1)) := {z | ε/2 < |u z ((i.val:ℝ)/n)|}
  refine ⟨⋃ i, A i,MeasurableSet.iUnion (fun i =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm _))),?_,?_⟩
  · exact (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (fun i _ => ht ((i.val:ℝ)/n))).trans_eq (by simp))
  intro z hz x hx
  obtain ⟨i,hi⟩ := slope_mesh hn hx
  let y := (i.val:ℝ)/n
  have hy : |u z y| ≤ ε/2 := le_of_not_gt fun h => hz (mem_iUnion.mpr ⟨i,h⟩)
  have he := (hl z x y).trans ((mul_le_mul_of_nonneg_left hi hd).trans hw)
  linarith only [he,hy,abs_sub_abs_le_abs_sub (u z x) (u z y)]

end OracleCount.KernelSlope
