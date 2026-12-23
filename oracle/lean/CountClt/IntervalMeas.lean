module

public import CountClt.Splits
public import AlmostSure.Measurable
import Mathlib.Tactic

/-! # The extreme counts of an interval are measurable

`winLo f n a b` and `winHi f n a b` are measurable for the field of the counts in [a,b). So the counts
of disjoint intervals are independent in the Poisson model. Partitions with rational knots suffice,
because a partition keeps its counts if its knots move to the left by a small amount. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f : ℝ → ℝ} {n m : ℕ} {w : Batch} {a b y : ℝ} {P : Bins}

/-- Sets of bins with rational ends, or ends at a or b. -/
def ratBins (a b : ℝ) : Set Bins :=
  range fun S : Finset (ratKnots a b × ratKnots a b) => S.image fun e => ((e.1:ℝ), (e.2:ℝ))

theorem ratBins_countable (a b : ℝ) : (ratBins a b).Countable := by
  have := (ratKnots_countable a b).to_subtype
  exact countable_range _

theorem move_ratBins (a b : ℝ) (G : ℕ) (P : Bins) : move (ratShift a b G) P ∈ ratBins a b := by
  classical
  let ρ (x : ℝ) : ratKnots a b := ⟨ratShift a b G x, ratShift_mem a b G x⟩
  refine ⟨P.image fun e => (ρ e.1, ρ e.2), ?_⟩
  simp only [move, Finset.image_image, ρ]
  rfl

/-- A partition can be replaced by one with rational knots, with the same number of occupied bins and
almost the same cost. -/
theorem exists_ratBins (hf : Continuous f) (hn : 0 < n) (hab : a < b) (hP : PartOn a b P)
    (hy : winCost f n w P < y) : ∃ Q ∈ ratBins a b, PartOn a b Q ∧
      (occ w Q).card = (occ w P).card ∧ winCost f n w Q < y := by
  classical
  have h := ratShift_left a b
  let S : Finset ℝ := knotSet P ∪ {a, b}
  have hS (x) (hx : x ∈ knotSet P) : x ∈ (S : Set ℝ) :=
    Finset.mem_coe.mpr (Finset.mem_union_left _ hx)
  have hmono := h.mono_on S
  have hc : ∀ᶠ i in atTop, ∀ e ∈ P,
      cnt w (ratShift a b i e.1) (ratShift a b i e.2) = cnt w e.1 e.2 :=
    (Finset.eventually_all _).mpr fun e he => by
      refine cnt_left w (h.lim _) (h.lim _) (h.le.mono fun _ h => h _) (h.le.mono fun _ h => h _)
        ?_ (hP.proper e he).2.1.le
      filter_upwards [hmono] with i hi
      exact (hi (hS _ (fst_mem he)) (hS _ (snd_mem he)) (hP.proper e he).2.1).le
  have hcost : Tendsto (fun i => ∑ e ∈ P, binCost f n w (ratShift a b i e.1, ratShift a b i e.2))
      atTop (𝓝 (winCost f n w P)) := tendsto_finsetSum _ fun e he => by
    refine binCost_tendsto hf hn w (h.lim _) (h.lim _) (h.le.mono fun _ h => h _)
      (h.le.mono fun _ h => h _) ?_ (hP.proper e he).2.1
    filter_upwards [hmono] with i hi
    exact (hi (hS _ (fst_mem he)) (hS _ (snd_mem he)) (hP.proper e he).2.1).le
  obtain ⟨i, h1, h2, h3⟩ := (hmono.and (hc.and (hcost.eventually_lt_const hy))).exists
  have hinj : InjOn (fun e : ℝ × ℝ => (ratShift a b i e.1, ratShift a b i e.2)) P :=
    move_inj (h1.mono fun x hx => hS x hx)
  refine ⟨_, move_ratBins a b i P, ?_, ?_, ?_⟩
  · have h4 := hP.move hab.le h1 (by simp [S]) (by simp [S]) hS
    rwa [h.left, h.right] at h4
  · rw [occ_move h2]
    exact Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  · rw [winCost, move, Finset.sum_image hinj]; exact h3

/-- The limiting counts in terms of countably many partitions and rational levels. -/
theorem mem_winCounts_rat (hf : Continuous f) (hn : 0 < n) (hab : a < b) :
    m ∈ winCounts f n a b w ↔ ∀ q : ℚ,
      (∃ P ∈ ratBins a b, PartOn a b P ∧ winCost f n w P < q) →
        ∃ P ∈ ratBins a b, PartOn a b P ∧ (occ w P).card = m ∧ winCost f n w P < q := by
  constructor
  · rintro hm q ⟨Q, -, hQ, hq⟩
    obtain ⟨P, hP, h1, rfl⟩ := hm ((q - winCost f n w Q)/2) (by linarith)
    exact exists_ratBins hf hn hab hP (by linarith [h1 Q hQ])
  · intro h ε hε
    let S : Set ℝ := winCost f n w '' {P | PartOn a b P}
    have hbd : BddBelow S := ⟨0, by
      rintro _ ⟨P, hP, rfl⟩
      exact Finset.sum_nonneg fun e he => binCost_nonneg f n w (hP.proper e he).2.1.le⟩
    have hne : S.Nonempty := ⟨_, _, PartOn.single hab, rfl⟩
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right (sInf S) hε)
    obtain ⟨_, ⟨Q, hQ, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hne h1
    obtain ⟨Q', h4, h5, -, h6⟩ := exists_ratBins hf hn hab hQ h3
    obtain ⟨P, -, hP, hc, h7⟩ := h q ⟨Q', h4, h5, h6⟩
    exact ⟨P, hP, fun R hR => by linarith [csInf_le hbd ⟨R, hR, rfl⟩], hc⟩

theorem winCost_measurable (hP : PartOn a b P) :
    Measurable[countField (Ico a b)] fun w => winCost f n w P := by
  let _ : MeasurableSpace Batch := countField (Ico a b)
  exact Finset.measurable_sum _ fun e he => binCost_measurable (a := a) (b := b) (W := id)
    (fun l r hl hr => cnt_region hl hr) f n (hP.proper e he).1 (hP.proper e he).2.2

theorem occ_card_measurable (hP : PartOn a b P) :
    Measurable[countField (Ico a b)] fun w => (occ w P).card := by
  let _ : MeasurableSpace Batch := countField (Ico a b)
  simp only [occ, Finset.card_filter]
  refine Finset.measurable_sum _ fun e he => ?_
  exact Measurable.ite (cnt_region (hP.proper e he).1 (hP.proper e he).2.2 measurableSet_Ioi)
    measurable_const measurable_const

/-- "m is a limiting count on [a,b)" is an event of the counts in [a,b). -/
theorem winCounts_measurable (hf : Continuous f) (hn : 0 < n) (hab : a < b) (m : ℕ) :
    MeasurableSet[countField (Ico a b)] {w | m ∈ winCounts f n a b w} := by
  let _ : MeasurableSpace Batch := countField (Ico a b)
  have hc := ratBins_countable a b
  have h : {w | m ∈ winCounts f n a b w} = ⋂ q : ℚ,
      (⋃ P ∈ ratBins a b, {w | PartOn a b P ∧ winCost f n w P < q})ᶜ ∪
        ⋃ P ∈ ratBins a b, {w | PartOn a b P ∧ (occ w P).card = m ∧ winCost f n w P < q} := by
    ext w
    simp only [mem_ofPred_eq, mem_winCounts_rat hf hn hab, mem_iInter, mem_union, mem_compl_iff,
      mem_iUnion, exists_prop, imp_iff_not_or]
  rw [h]
  refine .iInter fun q => (MeasurableSet.biUnion hc fun P _ => ?_).compl.union
    (.biUnion hc fun P _ => ?_)
  · by_cases hP : PartOn a b P
    · simpa only [hP, true_and] using measurableSet_lt (winCost_measurable hP) measurable_const
    · simp [hP]
  · by_cases hP : PartOn a b P
    · simp only [hP, true_and]
      exact (occ_card_measurable hP (measurableSet_singleton m)).inter
        (measurableSet_lt (winCost_measurable hP) measurable_const)
    · simp [hP]

/-- **Both extreme counts of an interval are measurable for the counts in it.** -/
theorem win_measurable (hf : Continuous f) (hn : 0 < n) (hab : a < b) :
    Measurable[countField (Ico a b)] (winLo f n a b) ∧
      Measurable[countField (Ico a b)] (winHi f n a b) := by
  let _ : MeasurableSpace Batch := countField (Ico a b)
  have hm := winCounts_measurable (f := f) hf hn hab
  have hcast : Measurable fun k : ℕ => (k:ℝ) := measurable_of_countable _
  constructor
  · refine hcast.comp (measurable_to_countable' fun k => ?_)
    have h : (fun w => sInf (winCounts f n a b w)) ⁻¹' {k} =
        {w | k ∈ winCounts f n a b w} ∩ ⋂ j ∈ Iio k, {w | j ∈ winCounts f n a b w}ᶜ := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
        mem_compl_iff, mem_Iio]
      constructor
      · rintro rfl
        exact ⟨(win_mem hf hn hab w).1, fun j hj h1 => (Nat.sInf_le h1).not_gt hj⟩
      · rintro ⟨h1, h2⟩
        exact le_antisymm (Nat.sInf_le h1) (not_lt.mp fun h3 => h2 _ h3 (win_mem hf hn hab w).1)
    rw [h]
    exact (hm k).inter (.biInter (to_countable _) fun j _ => (hm j).compl)
  · refine hcast.comp (measurable_to_countable' fun k => ?_)
    have h : (fun w => sSup (winCounts f n a b w)) ⁻¹' {k} =
        {w | k ∈ winCounts f n a b w} ∩ ⋂ j ∈ Ioi k, {w | j ∈ winCounts f n a b w}ᶜ := by
      ext w
      have hb := winCounts_bdd hf hn hab w
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
        mem_compl_iff, mem_Ioi]
      constructor
      · rintro rfl
        exact ⟨(win_mem hf hn hab w).2, fun j hj h1 => (le_csSup hb h1).not_gt hj⟩
      · rintro ⟨h1, h2⟩
        exact le_antisymm (not_lt.mp fun h3 => h2 _ h3 (win_mem hf hn hab w).2) (le_csSup hb h1)
    rw [h]
    exact (hm k).inter (.biInter (to_countable _) fun j _ => (hm j).compl)

theorem IsWin.measurable {win} (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (hab : a < b) :
    Measurable[countField (Ico a b)] (win f n a b) := by
  rcases hw with rfl | rfl
  · exact (win_measurable hf hn hab).1
  · exact (win_measurable hf hn hab).2

end OracleCount.CLT
