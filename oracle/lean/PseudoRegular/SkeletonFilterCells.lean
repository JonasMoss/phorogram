module

public import PseudoRegular.SkeletonFilter
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal Topology Function
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → Path}
variable {k : ℕ} {U : ChainRow k → Set ℝ} {b : ChainRow k → Bool} {j : ℕ}
  {l : ChainRow k → ℤ} {q : ChainRow k → ℚ}

theorem skeletonCells.endpoints (hc : skeletonCells U b j l q) (i : ChainRow k) :
    skeletonPoint j (b i) (l i) ∈ U i ∩ Ioo 0 1 ∧
    skeletonPoint j (b i) (l i + 1) ∈ U i ∩ Ioo 0 1 := by
  have hl : skeletonPoint j (b i) (l i) ≤ skeletonPoint j (b i) (l i+1) := by
    rw [skeletonPoint_succ]
    exact le_add_of_nonneg_right (skeletonWidth_pos j).le
  exact ⟨(hc.2 i).1 (left_mem_Icc.mpr hl),(hc.2 i).1 (right_mem_Icc.mpr hl)⟩

theorem skeletonCells.exterior (hc : skeletonCells U b j l q) (hd : Pairwise (Disjoint on U))
    (i : ChainRow k) (u : skeletonTimes U b j) :
    u.val.val ≤ skeletonPoint j (b i) (l i) ∨
      skeletonPoint j (b i) (l i) + skeletonWidth j ≤ u.val.val := by
  rw [← skeletonPoint_succ]
  by_contra! ht
  have hu := (hc.2 i).1 (show u.val.val ∈ Icc _ _ from ⟨ht.1.le,ht.2.le⟩)
  rcases u.property with h|h|⟨_,h⟩|⟨i',n,hi',he⟩
  · exact hu.2.1.ne' (by rw [h]; rfl)
  · exact hu.2.2.ne (by rw [h]; rfl)
  · exact h i hu.1
  · have hii : i = i' := by
      by_contra hne
      exact disjoint_left.mp (hd hne) hu.1 hi'
    subst i'
    rw [he] at ht
    simp only [skeletonPoint,add_lt_add_iff_left,mul_lt_mul_iff_left₀ (skeletonWidth_pos j)] at ht
    have hh : l i < n ∧ n < l i + 1 := by exact_mod_cast ht
    omega

theorem skeletonCells.measurable_eval (hy : Measurable Y)
    (hc : skeletonCells U b j l q) (i : ChainRow k)
    {n : ℤ} (hn : n = l i ∨ n = l i + 1) :
    Measurable[skeletonFilter hy U b j] (fun ω =>
      Y ω (projIcc 0 1 zero_le_one (skeletonPoint j (b i) n))) := by
  have hm : skeletonPoint j (b i) n ∈ U i ∩ Ioo 0 1 := by
    rcases hn with rfl|rfl
    · exact (hc.endpoints i).1
    · exact (hc.endpoints i).2
  have hp : projIcc 0 1 zero_le_one (skeletonPoint j (b i) n) ∈ skeletonTimes U b j := by
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm.2)]
    exact Or.inr (Or.inr (Or.inr ⟨i,n,hm.1,rfl⟩))
  exact skeletonFilter_eval hy hp

theorem skeletonCells.test_meas (hy : Measurable Y) (hc : skeletonCells U b j l q)
    (c D : ℝ) : MeasurableSet[skeletonFilter hy U b j]
      {ω | skeletonTest (fun t => Y ω (projIcc 0 1 zero_le_one t)) c D b j l} := by
  let m' := skeletonFilter hy U b j
  unfold skeletonTest
  simp only [ofPred_forall,ofPred_and]
  refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
  · exact measurableSet_lt ((hc.measurable_eval (m := m) hy i
      (Or.inl rfl)).sub_const c).norm measurable_const
  · exact measurableSet_lt ((hc.measurable_eval (m := m) hy i
      (Or.inr rfl)).sub_const c).norm measurable_const

end OracleCount.PseudoRegular
