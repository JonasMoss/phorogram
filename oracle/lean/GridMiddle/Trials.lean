module

public import GridMiddle.Affine

/-! Repeated trials at visits to a deterministic tube. Success at i
removes all probes from i+d onwards. Overlapping trials are allowed. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

variable {S : Finset ℕ} {n G d : ℕ} {E U : ℕ → Set Batch} {q : ℝ}

def live (S : Finset ℕ) (E U : ℕ → Set Batch) (d i : ℕ) : Set Batch :=
  E i ∩ ⋂ j ∈ S.filter (fun j => j+d ≤ i), (E j ∩ U j)ᶜ

theorem live_past_clock {τ : ℕ → ℝ} (ht : Monotone τ)
    (he : ∀ i ∈ S, MeasurableSet[regionField (Ico (τ 0) (τ i))] (E i))
    (hu : ∀ i ∈ S, MeasurableSet[regionField (Ico (τ i) (τ (i+d)))] (U i))
    {i : ℕ} (hi : i ∈ S) :
    MeasurableSet[regionField (Ico (τ 0) (τ i))] (live S E U d i) := by
  let _ := regionField (Ico (τ 0) (τ i))
  refine (he i hi).inter (MeasurableSet.biInter (Finset.countable_toSet _) ?_)
  intro j hj
  obtain ⟨hj,hji⟩ := Finset.mem_filter.mp hj
  have h1 := region_mono (measurableSet_Ico (a := τ 0) (b := τ j)) (measurableSet_Ico (a := τ 0) (b := τ i))
    (Ico_subset_Ico le_rfl (ht (by omega)))
  have h2 := region_mono (measurableSet_Ico (a := τ j) (b := τ (j+d))) (measurableSet_Ico (a := τ 0) (b := τ i))
    (Ico_subset_Ico (ht (Nat.zero_le j)) (ht hji))
  exact ((show MeasurableSet (E j) from h1 _ (he j hj)).inter (h2 _ (hu j hj))).compl

theorem live_past (he : ∀ i ∈ S, MeasurableSet[regionField (gridCell G 0 i)] (E i))
    (hu : ∀ i ∈ S, MeasurableSet[regionField (gridCell G i (i+d))] (U i))
    {i : ℕ} (hi : i ∈ S) :
    MeasurableSet[regionField (gridCell G 0 i)] (live S E U d i) :=
  live_past_clock (τ := fun i => cdf ((i:ℝ)/G)) (fun _ _ h => cdf_grid_mono G h) he hu hi

private theorem live_stop {i m : ℕ} {w : Batch} (hd : 0 < d) (hi : i ∈ S)
    (hw : w ∈ atHit S (live S E U d) m i) (hs : w ∈ U i) :
    hitTotal S (live S E U d) w ≤ m+d := by
  rw [rank_remaining hi hw]
  have hs' : ((S.filter (i < ·)).filter fun j => w ∈ live S E U d j) ⊆
      Finset.Ioo i (i+d) := by
    intro j hj
    obtain ⟨hj,hwj⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2,lt_of_not_ge fun h => ?_⟩
    exact (mem_iInter₂.mp hwj.2 i (Finset.mem_filter.mpr ⟨hi,h⟩)) ⟨hw.1.1,hs⟩
  have hc := Finset.card_le_card hs'
  rw [Nat.card_Ioo] at hc
  unfold hitTotal
  omega

/-- A conditional success probability at each visit yields a geometric
tail in units of the trial duration d, including for overlapping probes. -/
theorem live_tail_clock {τ : ℕ → ℝ} (ht : Monotone τ)
    (hd : 0 < d) (hq : q ≤ 1)
    (he : ∀ i ∈ S, MeasurableSet[regionField (Ico (τ 0) (τ i))] (E i))
    (hu : ∀ i ∈ S, MeasurableSet[regionField (Ico (τ i) (τ (i+d)))] (U i))
    (hp : ∀ i ∈ S, q ≤ (poissonSample uniformTime n).real (U i)) (k : ℕ) :
    (poissonSample uniformTime n).real {w | k*d < hitTotal S (live S E U d) w} ≤ (1-q)^k := by
  let P := poissonSample uniformTime n
  let F := live S E U d
  have past (m i : ℕ) (hi : i ∈ S) :
      MeasurableSet[regionField (Ico (τ 0) (τ i))] (atHit S F m i) := by
    refine @measurable_atHit Batch S F (regionField (Ico (τ 0) (τ i))) m i hi ?_
    intro j hj hji
    exact region_mono (measurableSet_Ico (a := τ 0) (b := τ j)) (measurableSet_Ico (a := τ 0) (b := τ i))
      (Ico_subset_Ico le_rfl (ht hji)) _ (live_past_clock ht he hu hj)
  have step (m : ℕ) :
      P.real {w | m+d < hitTotal S F w} ≤ (1-q)*P.real {w | m < hitTotal S F w} := by
    have sub : {w | m+d < hitTotal S F w} ⊆ ⋃ i ∈ S, atHit S F m i ∩ (U i)ᶜ := by
      intro w hw
      change m+d < hitTotal S F w at hw
      have h : w ∈ {w | m < hitTotal S F w} := (Nat.le_add_right m d).trans_lt hw
      rw [rank_partition] at h
      obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨i,hi,hwi,fun h => hw.not_ge (live_stop hd hi hwi h)⟩
    refine (measureReal_mono sub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    have hm (i) (hi : i ∈ S) : MeasurableSet (atHit S F m i) :=
      region_le (measurableSet_Ico (a := τ 0) (b := τ i)) _ (past m i hi)
    rw [rank_partition,measureReal_biUnion_finset (rank_disjoint S F m) hm,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hum : MeasurableSet (U i) :=
      region_le (measurableSet_Ico (a := τ i) (b := τ (i+d))) _ (hu i hi)
    unfold P
    rw [region_pair n (measurableSet_Ico (a := τ 0) (b := τ i)) (measurableSet_Ico (a := τ i) (b := τ (i+d)))
      (disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge h₂.1) (past m i hi) (MeasurableSet.compl (hu i hi)),
      probReal_compl_eq_one_sub hum,mul_comm]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hp i hi) _) measureReal_nonneg
  induction k with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ']
    exact (step _).trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq))

theorem live_tail (hd : 0 < d) (hq : q ≤ 1)
    (he : ∀ i ∈ S, MeasurableSet[regionField (gridCell G 0 i)] (E i))
    (hu : ∀ i ∈ S, MeasurableSet[regionField (gridCell G i (i+d))] (U i))
    (hp : ∀ i ∈ S, q ≤ (poissonSample uniformTime n).real (U i)) (k : ℕ) :
    (poissonSample uniformTime n).real {w | k*d < hitTotal S (live S E U d) w} ≤ (1-q)^k :=
  live_tail_clock (τ := fun i => cdf ((i:ℝ)/G)) (fun _ _ h => cdf_grid_mono G h) hd hq he hu hp k

end OracleCount.GridMiddle
