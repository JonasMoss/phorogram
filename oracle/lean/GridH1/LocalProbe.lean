module
public import GridH1.ClockSwing
public import GridH1.MarkedLeaves
public import Count.ZoneMax

/-! A predictable scan of local probes, stopping at the first successful swing. -/
open Set Real MeasureTheory Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridMiddle

def localScan (S : Finset ℕ) (E U : ℕ → Set Batch) (d i : ℕ) : Set Batch :=
  {w | w ∈ E i ∧ ∀ j ∈ S, ∀ _h : j < i, w ∈ localScan S E U d j → j+d ≤ i ∧ w ∉ U j}
termination_by i

variable {S : Finset ℕ} {τ : ℕ → ℝ} {E U : ℕ → Set Batch} {n d : ℕ} {q l r : ℝ}

/-- If every probe fails, each lies in a trial interval. -/
theorem localScan_cover {w : Batch} (hd : 0 < d) (fail : ∀ i ∈ S, w ∈ E i → w ∉ U i) :
    ∃ R ⊆ S, R.card = hitTotal S (localScan S E U d) w ∧
      ∀ i ∈ S, w ∈ E i → ∃ j ∈ R, j ≤ i ∧ i < j+d := by
  refine ⟨S.filter (fun i => w ∈ localScan S E U d i), Finset.filter_subset _ _, rfl, ?_⟩
  intro i hi he
  by_cases h : w ∈ localScan S E U d i
  · exact ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩,le_rfl,by omega⟩
  rw [localScan] at h
  simp only [mem_ofPred_eq, he, true_and] at h
  push Not at h
  obtain ⟨j,hj,lt,hit,h⟩ := h
  refine ⟨j,Finset.mem_filter.mpr ⟨hj,hit⟩,lt.le,lt_of_not_ge fun le => ?_⟩
  rw [localScan] at hit
  exact fail j hj hit.1 (h le)

theorem localScan_past (ht : Monotone τ)
    (he : ∀ i ∈ S, MeasurableSet[regionField (Ioo l (τ i))] (E i))
    (hu : ∀ i ∈ S, MeasurableSet[regionField (Ico (τ i) (τ (i+d)))] (U i))
    (hl : ∀ i ∈ S, l < τ i) (i) (hi : i ∈ S) :
    MeasurableSet[regionField (Ioo l (τ i))] (localScan S E U d i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let _ := regionField (Ioo l (τ i))
    rw [localScan, ofPred_and]
    refine (he i hi).inter ?_
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      MeasurableSet.iInter fun lt => ?_
    have m : MeasurableSet (localScan S E U d j) :=
      region_mono measurableSet_Ioo measurableSet_Ioo
        (Ioo_subset_Ioo le_rfl (ht lt.le)) _ (ih j lt hj)
    by_cases h : j+d ≤ i
    · have u : MeasurableSet (U j) :=
        region_mono measurableSet_Ico measurableSet_Ioo
          (fun _ hx => ⟨(hl j hj).trans_le hx.1,hx.2.trans_le (ht h)⟩) _ (hu j hj)
      simp only [h,true_and,imp_iff_not_or,ofPred_or]
      exact m.compl.union u.compl
    · simp only [h,false_and,imp_false]
      exact m.compl

theorem localScan_tail (ht : Monotone τ) (hq : q ≤ 1)
    (he : ∀ i ∈ S, MeasurableSet[regionField (Ioo l (τ i))] (E i))
    (hu : ∀ i ∈ S, MeasurableSet[regionField (Ico (τ i) (τ (i+d)))] (U i))
    (hl : ∀ i ∈ S, l < τ i)
    (hp : ∀ i ∈ S, q ≤ (poissonSample uniformTime n).real (U i)) (k : ℕ) :
    (poissonSample uniformTime n).real {w | k < hitTotal S (localScan S E U d) w} ≤ (1-q)^k := by
  let P := poissonSample uniformTime n
  let F := localScan S E U d
  have past (m i : ℕ) (hi : i ∈ S) :
      MeasurableSet[regionField (Ioo l (τ i))] (atHit S F m i) := by
    refine @measurable_atHit Batch S F (regionField (Ioo l (τ i))) m i hi ?_
    intro j hj hji
    exact region_mono measurableSet_Ioo measurableSet_Ioo (Ioo_subset_Ioo le_rfl (ht hji))
      _ (localScan_past ht he hu hl j hj)
  have step (m : ℕ) :
      P.real {w | m+1 < hitTotal S F w} ≤ (1-q)*P.real {w | m < hitTotal S F w} := by
    have sub : {w | m+1 < hitTotal S F w} ⊆ ⋃ i ∈ S, atHit S F m i ∩ (U i)ᶜ := by
      intro w hw
      change m+1 < hitTotal S F w at hw
      have h : w ∈ {w | m < hitTotal S F w} := (Nat.le_succ _).trans_lt hw
      rw [rank_partition] at h
      obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp h
      refine mem_iUnion₂.mpr ⟨i,hi,hwi,fun good => ?_⟩
      rw [rank_remaining hi hwi] at hw
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.lt_of_add_lt_add_left
        (by simpa only [add_zero] using hw : m+1+0 < m+1+hitTotal (S.filter (i < ·)) F w))
      obtain ⟨hmem,hit⟩ := Finset.mem_filter.mp hj
      unfold F at hit
      rw [localScan] at hit
      exact (hit.2 i hi (Finset.mem_filter.mp hmem).2 hwi.1).2 good
    refine (measureReal_mono sub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    have hm (i) (hi : i ∈ S) : MeasurableSet (atHit S F m i) :=
      region_le measurableSet_Ioo _ (past m i hi)
    rw [rank_partition,measureReal_biUnion_finset (rank_disjoint S F m) hm,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hum : MeasurableSet (U i) := region_le measurableSet_Ico _ (hu i hi)
    unfold P
    rw [region_pair n (measurableSet_Ioo (a := l) (b := τ i)) (measurableSet_Ico (a := τ i) (b := τ (i+d)))
      (disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge h₂.1) (past m i hi) (MeasurableSet.compl (hu i hi)),
      probReal_compl_eq_one_sub hum,mul_comm]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hp i hi) _) measureReal_nonneg
  induction k with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    rw [pow_succ']
    exact (step _).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq))

end OracleCount.GridH1
