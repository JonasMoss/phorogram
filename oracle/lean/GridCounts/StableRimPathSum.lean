module
public import GridCounts.StableSideRare
import Mathlib.Tactic

/-! # Summing the thresholds in an exponential tail bound

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Give each tested bin its own nonnegative integer threshold. A geometric
weight pays for their joint choice, even without an a priori upper bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem rimPath_sum {j : ℕ} {A : ℝ} (ha : 0 ≤ A) (E : (ℕ → ℕ) → Set (Path × Path))
    (hc : ∀ N M, (∀ i < j, N i = M i) → E N ⊆ E M)
    (hb : ∀ N, lineLaw.real (E N) ≤ A * (1/2:ℝ)^(∑ i ∈ range j, N i)) :
    lineLaw.real {p | ∃ N, p ∈ E N} ≤ A * 2^j := by
  let F (m : ℕ) := {p | ∃ N, (∀ i < j, N i < m) ∧ p ∈ E N}
  have hm : Monotone F := by
    rintro m n h p ⟨N,hn,hp⟩
    exact ⟨N,fun i hi => (hn i hi).trans_le h,hp⟩
  have hf (m : ℕ) : lineLaw.real (F m) ≤ A * 2^j := by
    let V (f : Fin j → Fin m) (i : ℕ) := if h : i < j then (f ⟨i,h⟩).val else 0
    have hs : F m ⊆ ⋃ f, E (V f) := by
      rintro p ⟨N,hn,hp⟩
      let f (i : Fin j) : Fin m := ⟨N i,hn i i.isLt⟩
      exact Set.mem_iUnion.mpr ⟨f,hc N (V f) (fun i hi => by simp [V,hi,f]) hp⟩
    refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    let w (i : Fin m) := (1/2:ℝ)^i.val
    have hw (f : Fin j → Fin m) : lineLaw.real (E (V f)) ≤ A * ∏ i, w (f i) := by
      refine (hb (V f)).trans_eq ?_
      rw [← Fin.sum_univ_eq_sum_range,← prod_pow_eq_pow_sum]
      simp [w,V]
    refine (sum_le_sum (fun f _ => hw f)).trans ?_
    rw [← mul_sum,← Fintype.sum_pow]
    have hg : ∑ i : Fin m, w i ≤ 2 := by
      have h := sum_geometric_two_le m
      rw [← Fin.sum_univ_eq_sum_range] at h
      exact h
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold w; positivity) hg j) ha
  have hs : {p | ∃ N, p ∈ E N} ⊆ ⋃ m, F m := by
    rintro p ⟨N,hp⟩
    refine Set.mem_iUnion.mpr ⟨(range j).sup N + 1,N,?_,hp⟩
    exact fun i hi => Nat.lt_succ_of_le (le_sup (f:=N) (mem_range.mpr hi))
  refine (measureReal_mono hs).trans ?_
  have hh : lineLaw (⋃ m, F m) ≤ ENNReal.ofReal (A * 2^j) := by
    rw [hm.measure_iUnion]
    refine iSup_le fun m => ?_
    have h := ENNReal.ofReal_le_ofReal (hf m)
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal (by positivity))

end OracleCount.GridCone
