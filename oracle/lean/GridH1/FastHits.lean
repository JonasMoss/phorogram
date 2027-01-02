module

public import GridMiddle.HitTail

/-! A short-window first moment gives a stronger tail on a long window.
Each group of hits either consumes a block of time or pays a probability factor. -/
open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridMiddle
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Finset ℕ} {E : ℕ → Set Ω} {L t : ℕ}

theorem fast_hits (he : ∀ i ∈ S, MeasurableSet (E i)) (ht : 0 < t)
    (hnext : ∀ T ⊆ S, ∀ m i : ℕ, i ∈ T → (∀ j ∈ T, j ≤ i+L) →
      ∑ j ∈ T.filter (i < ·), P.real (atHit T E m i ∩ E j) ≤
        (t:ℝ)/4*P.real (atHit T E m i)) (k b : ℕ)
    (span : ∀ i ∈ S, ∀ j ∈ S, j < i+b*(L+1)) :
    P.real {w | k*t < hitTotal S E w} ≤ 4^b * (1/2:ℝ)^k := by
  induction k generalizing S b with
  | zero =>
    rw [pow_zero,mul_one]
    exact measureReal_le_one.trans (one_le_pow₀ (by norm_num))
  | succ k ih =>
    cases b with
    | zero =>
      have : S = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
        simpa using span i hi i hi
      simp [this,hitTotal]
    | succ b =>
      let T := S.filter fun i => ∀ j ∈ S, j ≤ i+L
      let U := S.filter fun i => ∃ j ∈ S, i+L < j
      have sub : U ⊆ S := Finset.filter_subset _ _
      have short : ∀ i ∈ U, ∀ j ∈ U, j < i+b*(L+1) := by
        intro i hi j hj
        obtain ⟨z,hz,hz'⟩ := (Finset.mem_filter.mp hj).2
        have := span i (sub hi) z hz
        rw [Nat.succ_mul] at this
        omega
      let m := k*t
      let F i := atHit S E m i ∩ {w | t ≤ hitTotal (S.filter (i < ·)) E w}
      have hm (i) (hi : i ∈ S) : MeasurableSet (atHit S E m i) :=
        measurable_atHit hi fun j hj _ => he j hj
      have cover : {w | (k+1)*t < hitTotal S E w} ⊆
          {w | m < hitTotal U E w} ∪ ⋃ i ∈ T, F i := by
        intro w hw
        change (k+1)*t < hitTotal S E w at hw
        rw [Nat.succ_mul] at hw
        have h : w ∈ {w | m < hitTotal S E w} := (Nat.le_add_right m t).trans_lt hw
        rw [rank_partition] at h
        obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp h
        by_cases h : ∀ j ∈ S, j ≤ i+L
        · right
          rw [rank_remaining hi hwi] at hw
          exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩,hwi,
            show t ≤ hitTotal (S.filter (i < ·)) E w by unfold m at *; omega⟩
        left
        push Not at h
        obtain ⟨j,hj,hij⟩ := h
        have eq : U.filter (· < i) = S.filter (· < i) := by
          ext x
          simp only [U,Finset.mem_filter]
          exact ⟨fun a => ⟨a.1.1,a.2⟩, fun a => ⟨⟨a.1,j,hj,by omega⟩,a.2⟩⟩
        rw [rank_partition]
        refine mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,j,hj,hij⟩,hwi.1,?_⟩
        change hitTotal (U.filter (· < i)) E w = m
        rw [eq]; exact hwi.2
      have fast : P.real (⋃ i ∈ T, F i) ≤ 1/4 * P.real {w | m < hitTotal S E w} := by
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        rw [rank_partition,measureReal_biUnion_finset (rank_disjoint S E m) hm,Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
          (show T ⊆ S from Finset.filter_subset _ _) (fun _ _ _ => by positivity))
        intro i hi
        obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < t)
        exact (mark_hits (hm i hi) (fun j hj => he j (Finset.mem_filter.mp hj).1) t).trans
          ((hnext S (by exact fun _ h => h) m i hi hd).trans_eq (by ring))
      refine (measureReal_mono cover).trans ((measureReal_union_le _ _).trans ?_)
      refine (add_le_add (ih (fun i hi => he i (sub hi))
        (fun V hv => hnext V (hv.trans sub)) b short)
        (fast.trans (mul_le_mul_of_nonneg_left (ih he hnext (b+1) span) (by norm_num)))).trans_eq ?_
      rw [pow_succ,pow_succ]
      ring

end OracleCount.GridH1
