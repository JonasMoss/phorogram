module

public import GridCounts.Hit

/-! A geometric tail from a bound on the expected number of later
hits on each event that the current site is the (m+1)-st hit. -/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

variable {Ω : Type*} {S : Finset ℕ} {E : ℕ → Set Ω}

def hitTotal (S : Finset ℕ) (E : ℕ → Set Ω) (w : Ω) : ℕ :=
  (S.filter fun i => w ∈ E i).card

def atHit (S : Finset ℕ) (E : ℕ → Set Ω) (m i : ℕ) : Set Ω :=
  E i ∩ {w | hitTotal (S.filter (· < i)) E w = m}

theorem measurable_hitTotal [MeasurableSpace Ω] (h : ∀ i ∈ S, MeasurableSet (E i)) :
    Measurable (hitTotal S E) := by
  unfold hitTotal
  simp only [Finset.card_filter]
  exact Finset.measurable_sum _ fun i hi =>
    Measurable.ite (h i hi) measurable_const measurable_const

theorem measurable_atHit [MeasurableSpace Ω] {m i : ℕ} (hi : i ∈ S)
    (h : ∀ j ∈ S, j ≤ i → MeasurableSet (E j)) : MeasurableSet (atHit S E m i) :=
  (h i hi le_rfl).inter ((measurable_hitTotal (S := S.filter (· < i)) (E := E)
    fun j hj => h j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2.le)
    (measurableSet_singleton m))

private theorem rank_exists (A : Finset ℕ) (m : ℕ) (hm : m < A.card) :
    ∃ i ∈ A, (A.filter (· < i)).card = m := by
  induction A using Finset.induction_on_max with
  | empty => simp at hm
  | insert a A ha ih =>
    rw [Finset.card_insert_of_notMem (fun h => (ha a h).false)] at hm
    by_cases h : m < A.card
    · obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,Finset.mem_insert_of_mem hi,by simp [Finset.filter_insert,(ha i hi).not_gt,he]⟩
    · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
      simp [Finset.filter_insert,Finset.filter_true_of_mem ha,show A.card = m by omega]

private theorem rank_strict {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hij : i < j) :
    (A.filter (· < i)).card < (A.filter (· < j)).card := by
  apply Finset.card_lt_card
  refine ⟨fun k hk => ?_,fun h => ?_⟩
  · obtain ⟨hk,hki⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk,hki.trans hij⟩
  · exact (lt_irrefl i) (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hi,hij⟩))).2

theorem rank_eq {m i : ℕ} {w : Ω} (hw : w ∈ atHit S E m i) :
    ((S.filter fun j => w ∈ E j).filter (· < i)).card = m := by
  have h := hw.2
  change hitTotal (S.filter (· < i)) E w = m at h
  simpa only [hitTotal,Finset.filter_filter,and_comm] using h

theorem rank_partition (S : Finset ℕ) (E : ℕ → Set Ω) (m : ℕ) :
    {w | m < hitTotal S E w} = ⋃ i ∈ S, atHit S E m i := by
  ext w
  constructor
  · intro hw
    obtain ⟨i,hi,he⟩ := rank_exists (S.filter fun i => w ∈ E i) m hw
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    refine mem_iUnion₂.mpr ⟨i,hi,hi',?_⟩
    change hitTotal (S.filter (· < i)) E w = m
    simpa only [hitTotal,Finset.filter_filter,and_comm] using he
  · intro hw
    obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp hw
    change m < hitTotal S E w
    rw [← rank_eq hwi]
    exact (rank_strict (Finset.mem_filter.mpr ⟨hi,hwi.1⟩) (Nat.lt_succ_self i)).trans_le
      (Finset.card_filter_le _ _)

theorem rank_disjoint (S : Finset ℕ) (E : ℕ → Set Ω) (m : ℕ) :
    (S : Set ℕ).PairwiseDisjoint (atHit S E m) := by
  intro i hi j hj hne
  apply Set.disjoint_left.mpr
  intro w hw hw'
  have eq := (rank_eq hw).trans (rank_eq hw').symm
  rcases lt_or_gt_of_ne hne with h|h
  · exact (rank_strict (Finset.mem_filter.mpr ⟨hi,hw.1⟩) h).ne eq
  · exact (rank_strict (Finset.mem_filter.mpr ⟨hj,hw'.1⟩) h).ne eq.symm

theorem rank_remaining {m i : ℕ} {w : Ω} (hi : i ∈ S) (hw : w ∈ atHit S E m i) :
    hitTotal S E w = m + 1 + hitTotal (S.filter (i < ·)) E w := by
  let A := S.filter fun j => w ∈ E j
  have h : i ∈ A := Finset.mem_filter.mpr ⟨hi,hw.1⟩
  have eq : A = (A.filter (· < i)) ∪ {i} ∪ (A.filter (i < ·)) := by
    ext j
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_singleton]
    grind
  change A.card = _
  conv => lhs; rw [eq]
  rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]; grind),
    Finset.card_union_of_disjoint (by simp),Finset.card_singleton,show (A.filter (· < i)).card = m from rank_eq hw]
  simp only [A,hitTotal,Finset.filter_filter,and_comm]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem mark_hits {A : Set Ω} (ha : MeasurableSet A)
    (he : ∀ i ∈ S, MeasurableSet (E i)) (t : ℕ) :
    (t:ℝ)*P.real (A ∩ {w | t ≤ hitTotal S E w}) ≤ ∑ i ∈ S, P.real (A ∩ E i) := by
  let f (i : ℕ) := (A ∩ E i).indicator (fun _ => (1:ℝ))
  have hi (i) (h : i ∈ S) : Integrable (f i) P :=
    (integrable_const _).indicator (ha.inter (he i h))
  have h0 (w) : 0 ≤ ∑ i ∈ S, f i w :=
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hsub : A ∩ {w | t ≤ hitTotal S E w} ⊆ {w | (t:ℝ) ≤ ∑ i ∈ S, f i w} := by
    intro w hw
    have h := Nat.cast_le (α := ℝ) |>.mpr (show t ≤ hitTotal S E w from hw.2)
    simpa [f,Set.indicator,hw.1,Finset.sum_boole,hitTotal] using h
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Nat.cast_nonneg t)).trans ?_
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) (integrable_finsetSum _ hi) _).trans ?_
  rw [integral_finsetSum _ hi]
  exact le_of_eq (Finset.sum_congr rfl fun i h => integral_indicator_one (ha.inter (he i h)))

/-- Every t further hits cost a factor of two. The past can influence the
hit at i and all previous hits. Only the sum of joint probabilities is needed. -/
theorem hit_tail (he : ∀ i ∈ S, MeasurableSet (E i)) {t : ℕ} (ht : 0 < t)
    (hnext : ∀ m i : ℕ, i ∈ S →
      ∑ j ∈ S.filter (i < ·), P.real (atHit S E m i ∩ E j) ≤
        (t:ℝ)/2*P.real (atHit S E m i)) (k : ℕ) :
    P.real {w | k*t < hitTotal S E w} ≤ (1/2:ℝ)^k := by
  have step (m : ℕ) :
      P.real {w | m+t < hitTotal S E w} ≤ 1/2 * P.real {w | m < hitTotal S E w} := by
    let F i := atHit S E m i ∩ {w | t ≤ hitTotal (S.filter (i < ·)) E w}
    have hm (i) (hi : i ∈ S) : MeasurableSet (atHit S E m i) :=
      measurable_atHit hi fun j hj _ => he j hj
    have hsub : {w | m+t < hitTotal S E w} ⊆ ⋃ i ∈ S, F i := by
      intro w hw
      change m+t < hitTotal S E w at hw
      have h : w ∈ {w | m < hitTotal S E w} := (Nat.le_add_right m t).trans_lt hw
      rw [rank_partition] at h
      obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp h
      rw [rank_remaining hi hwi] at hw
      exact mem_iUnion₂.mpr ⟨i,hi,hwi,show t ≤ hitTotal (S.filter (i < ·)) E w by omega⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    rw [rank_partition,measureReal_biUnion_finset (rank_disjoint S E m) hm,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < t)
    exact (mark_hits (hm i hi) (fun j hj => he j (Finset.mem_filter.mp hj).1) t).trans
      ((hnext m i hi).trans_eq (by ring))
  induction k with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ']
    exact (step _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end OracleCount.GridMiddle
