module

public import GridH1.JumpProbability
public import GridH1.ZeroVisits

/-! At fixed resolution ratios, holes occupy a vanishing share for every set. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic Metric
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

theorem holes_vanish (O : Set ℝ) (A B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (N M : ℕ) (w : ℝ), width N + w < δ →
      ((holeCandidates N A B w (1/width M) O).card:ℝ)*width M ≤ ε := by
  let U := interior (O ∩ Icc A B)
  have fin : volume U ≠ ⊤ := ((measure_mono
    (show U ⊆ Icc A B from interior_subset.trans inter_subset_right)).trans_lt measure_Icc_lt_top).ne
  obtain ⟨K,sub,hk,small⟩ := isOpen_interior.measurableSet.exists_isCompact_sdiff_lt fin
    (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨δ,hd,close⟩ := hk.exists_thickening_subset_open isOpen_interior sub
  refine ⟨δ,hd,?_⟩
  intro N M w scale
  let S := holeCandidates N A B w (1/width M) O
  have holes (z) (hz : z ∈ S) : ∃ l r, left N z ≤ l ∧ r ≤ right N z ∧
      width M < r-l ∧ Ioo l r ⊆ U \ K := by
    obtain ⟨⟨x,hx,y,_,out,dist⟩,l,r,hl,hr,al,lr,rb,big,iso⟩ := (Finset.mem_filter.mp hz).2
    rw [one_div,inv_mul_eq_div,lt_div_iff₀ (width_pos M),one_mul] at big
    refine ⟨l,r,hl,hr,big,?_⟩
    have inside : Ioo l r ⊆ O ∩ Icc A B := by
      intro t ht
      have m : t ∈ Icc A B := ⟨al.trans ht.1.le,ht.2.le.trans rb⟩
      exact ⟨iso t m (by linarith [ht.1]) (by linarith [ht.2]),m⟩
    intro t ht
    refine ⟨interior_maximal inside isOpen_Ioo ht,fun h => out
      (interior_subset (close (mem_thickening_iff.mpr ⟨t,h,?_⟩))).1⟩
    rw [Real.dist_eq,abs_lt]
    rw [abs_le] at dist
    constructor <;> linarith [hx.1,hx.2,ht.1,ht.2,right_sub_left N z]
  choose! l r specs using holes
  have sep := level_intervals S (fun z hz => Finset.mem_range.mp (Finset.mem_filter.mp hz).1)
  have dis : (↑S : Set ℕ).PairwiseDisjoint (fun z => Ioo (l z) (r z)) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x xi xj
    rcases sep.sep (show (⟨i,hi⟩ : S) ≠ ⟨j,hj⟩ from fun e => ne (congrArg Subtype.val e)) with h|h
    · exact (not_lt.mpr (((specs i hi).2.1.trans h).trans (specs j hj).1)) (xj.1.trans xi.2)
    · exact (not_lt.mpr (((specs j hj).2.1.trans h).trans (specs i hi).1)) (xi.1.trans xj.2)
  calc
    (S.card:ℝ)*width M = ∑ _i ∈ S, width M := by simp
    _ ≤ ∑ i ∈ S, volume.real (Ioo (l i) (r i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := (specs i hi).2.2.1
      rw [Real.volume_real_Ioo_of_le (by linarith [width_pos M])]
      exact h.le
    _ = _ := (measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ioo)
      (fun _ _ => measure_Ioo_lt_top.ne)).symm
    _ ≤ volume.real (U \ K) := measureReal_mono (iUnion₂_subset fun i hi =>
      (specs i hi).2.2.2) (ne_top_of_le_ne_top fin (measure_mono sdiff_subset))
    _ ≤ ε := (ENNReal.toReal_lt_of_lt_ofReal small).le

theorem band_depth {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ i, x ≤ width i ∧ width i ≤ 2*x := by
  obtain ⟨i,h,b⟩ := exists_nat_pow_near_of_lt_one hx hx1 (by norm_num : (0:ℝ)<1/2)
    (by norm_num)
  rw [pow_succ] at h
  exact ⟨i,b,by unfold width; linarith⟩
end OracleCount.GridH1
