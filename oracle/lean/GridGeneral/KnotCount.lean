module

public import GridGeneral.Flat

/-! # From sites to the number of bins

A bin is counted at its left end. So the number of occupied bins is at least the number of sites
that are knots of every best grid partition and start a nonempty cell. It is at most
1 + 2G/M plus the number of sites between two short bins. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {n G M : ℕ} {X : Fin n → ℝ} {B : Bins}

theorem left_inj (h : PartitionOn (OnGrid G) B) : InjOn Prod.fst (B : Set (ℝ × ℝ)) := by
  intro e he d hd hed
  rcases h.sep _ he _ hd with h' | h' | h'
  · exact h'
  · exact ((h.proper _ he).2.1.not_ge (h'.trans_eq hed.symm)).elim
  · exact ((h.proper _ hd).2.1.not_ge (h'.trans_eq hed)).elim

theorem sum_widths (h : PartitionOn (OnGrid G) B) : ∑ e ∈ B, (e.2 - e.1) = 1 := by
  have h1 := (h.integrate (n := 0) (fun _ => 0) (fun _ _ => 1) fun _ => continuous_const).2
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
  exact h1.symm

/-- Bins of more than M cells. -/
def longBins (G M : ℕ) (B : Bins) : Bins := by
  classical exact B.filter fun e => (M:ℝ)/G < e.2 - e.1

/-- At most G/M bins have more than M cells. -/
theorem long_card (hG : 0 < G) (h : PartitionOn (OnGrid G) B) :
    (M:ℝ) * (longBins G M B).card ≤ G := by
  classical
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 : (longBins G M B).card • ((M:ℝ)/G) ≤ ∑ e ∈ longBins G M B, (e.2-e.1) :=
    Finset.card_nsmul_le_sum _ _ _ fun e he => (Finset.mem_filter.1 he).2.le
  have h2 : ∑ e ∈ longBins G M B, (e.2-e.1) ≤ ∑ e ∈ B, (e.2-e.1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ =>
      sub_nonneg.2 (h.proper e he).2.1.le
  rw [sum_widths h] at h2
  have h3 := h1.trans h2
  rw [nsmul_eq_mul, mul_div_assoc', div_le_one hG'] at h3
  linarith

theorem mem_long (hG : 0 < G) {i j : ℕ} (h : (gp G i, gp G j) ∈ B) (hij : i + M < j) :
    (gp G i, gp G j) ∈ longBins G M B := by
  classical
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  refine Finset.mem_filter.2 ⟨h, ?_⟩
  have : (i:ℝ) + M < j := by exact_mod_cast hij
  simp only [gp]
  rw [← sub_div, div_lt_div_iff_of_pos_right hG']
  linarith

open scoped Classical in
/-- Upper bound for the number of bins. -/
theorem bins_le (hG : 0 < G) (hB : GridFit f X G B) : (B.card:ℝ) ≤
    1 + 2 * (longBins G M B).card +
      ∑ i ∈ Finset.range G, if X ∈ ShortAt f n G M i then 1 else 0 := by
  let T := (Finset.range G).filter fun i => X ∈ ShortAt f n G M i
  have h1 : B.image Prod.fst ⊆ {0} ∪ (longBins G M B).image Prod.fst ∪
      (longBins G M B).image Prod.snd ∪ T.image (gp G) := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨i, j, hij, hj, rfl⟩ := bin_index hG hB.1 he
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Or.inl (Or.inl (Or.inl (by simp [gp])))
    obtain ⟨a, ha, hab⟩ := bin_before hG hB.1 (knot_left hB.1 he) hi (hij.le.trans hj)
    by_cases h2 : j ≤ i + M
    · by_cases h3 : i ≤ a + M
      · refine Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2
          ⟨Finset.mem_range.2 (hij.trans_le hj), B, hB, a, j, ha, hij, h3, h2, hab, he⟩, rfl⟩)
      · exact Or.inl (Or.inr (Finset.mem_image.2 ⟨_, mem_long hG hab (not_le.1 h3), rfl⟩))
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨_, mem_long hG he (not_le.1 h2), rfl⟩)))
  have h2 : B.card ≤ 1 + (longBins G M B).card + (longBins G M B).card + T.card := by
    rw [← Finset.card_image_of_injOn (left_inj hB.1)]
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
        (add_le_add (Finset.card_singleton _).le Finset.card_image_le)) Finset.card_image_le))
          Finset.card_image_le))
  have h3 : ∑ i ∈ Finset.range G, (if X ∈ ShortAt f n G M i then (1:ℝ) else 0) = T.card := by
    rw [Finset.sum_boole]
  rw [h3]
  have h4 : (B.card:ℝ) ≤ 1 + (longBins G M B).card + (longBins G M B).card + T.card := by
    exact_mod_cast h2
  linarith

/-- The site i is a knot of every best grid partition, and the cell to its right is not empty. -/
def FullKnot (f : ℝ → ℝ) (n G i : ℕ) : Set (Fin n → ℝ) :=
  {X | ∀ B, GridFit f X G B → IsKnot B (gp G i)} ∩ {X | 0 < sampleMass X (gp G i) (gp G (i+1))}

theorem full_measurable (hf : Continuous f) (n G i : ℕ) : MeasurableSet (FullKnot f n G i) := by
  have h : {X : Fin n → ℝ | ∀ B, GridFit f X G B → IsKnot B (gp G i)} =
      {X | ∃ B, GridFit f X G B ∧ ¬ IsKnot B (gp G i)}ᶜ := by
    ext X; simp
  rw [FullKnot, h]
  exact (someFit_measurable hf n G _).compl.inter
    (measurableSet_lt measurable_const (measurable_sampleMass n _ _))

open scoped Classical in
/-- Lower bound for the number of occupied bins. -/
theorem le_occupied (hG : 0 < G) (hB : GridFit f X G B) :
    ∑ i ∈ Finset.range G, (if X ∈ FullKnot f n G i then (1:ℝ) else 0) ≤ occupied X B := by
  rw [Finset.sum_boole]
  have h1 : ((Finset.range G).filter fun i => X ∈ FullKnot f n G i).image (gp G) ⊆
      (B.filter fun e => 0 < sampleMass X e.1 e.2).image Prod.fst := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hi, h2, h3⟩ := Finset.mem_filter.1 hi
    obtain ⟨j, hij, -, hj⟩ := bin_after hG hB.1 (h2 B hB) (Finset.mem_range.1 hi)
    refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hj, ?_⟩, rfl⟩
    have h4 := sampleMass_split X ((gp_lt hG).2 (Nat.lt_succ_self i)).le
      ((gp_le hG).2 (Nat.succ_le_iff.2 hij))
    have h5 := (sampleMass_mem X (gp G (i+1)) (gp G j)).1
    dsimp only
    rw [← h4]
    exact add_pos_of_pos_of_nonneg h3 h5
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ fun i j h => (gp_inj hG).1 h] at h2
  exact_mod_cast h2

/-- The occupied bins of some best grid partition lie between the two counts. -/
theorem counts_between (hG : 0 < G) (X : Fin n → ℝ) : ∃ B, GridFit f X G B ∧
    gridMinOf f G X ≤ occupied X B ∧ (occupied X B : ℝ) ≤ gridMaxOf f G X := by
  classical
  obtain ⟨B, hB⟩ := exists_fit f X hG
  refine ⟨B, hB, ?_, ?_⟩
  · refine (ciInf_le (Set.finite_range _).bddBelow ⟨B, mem_gridPartitions.2 hB.1⟩).trans_eq ?_
    simp only [ite_eq_left hB]
  · refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove
      ⟨B, mem_gridPartitions.2 hB.1⟩)
    simp only [ite_eq_left hB]

theorem gridMin_le_max (hG : 0 < G) (X : Fin n → ℝ) : gridMinOf f G X ≤ gridMaxOf f G X := by
  obtain ⟨B, -, h1, h2⟩ := counts_between (f := f) hG X
  exact h1.trans h2

open scoped Classical in
theorem le_gridMin (hG : 0 < G) (X : Fin n → ℝ) :
    ∑ i ∈ Finset.range G, (if X ∈ FullKnot f n G i then (1:ℝ) else 0) ≤ gridMinOf f G X := by
  obtain ⟨B, hB⟩ := exists_fit f X hG
  have : Nonempty ↥(gridPartitions G) := ⟨⟨B, mem_gridPartitions.2 hB.1⟩⟩
  refine le_ciInf fun C => ?_
  split_ifs with h
  · exact le_occupied hG h
  · exact (le_occupied hG hB).trans (by exact_mod_cast hB.1.occupied_le X)

open scoped Classical in
theorem gridMax_le (hG : 0 < G) (hM : 0 < M) (X : Fin n → ℝ) : gridMaxOf f G X ≤
    1 + 2 * (G/M:ℝ) + ∑ i ∈ Finset.range G, if X ∈ ShortAt f n G M i then 1 else 0 := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ ∑ i ∈ Finset.range G, if X ∈ ShortAt f n G M i then (1:ℝ) else 0 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  obtain ⟨B, hB⟩ := exists_fit f X hG
  have : Nonempty ↥(gridPartitions G) := ⟨⟨B, mem_gridPartitions.2 hB.1⟩⟩
  refine ciSup_le fun C => ?_
  split_ifs with h
  · have h1 : (occupied X C.1:ℝ) ≤ C.1.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 : ((longBins G M C.1).card:ℝ) ≤ G/M := by
      rw [le_div_iff₀ hM', mul_comm]; exact long_card hG h.1
    linarith [bins_le (M := M) hG h]
  · positivity

theorem gridMin_measurable (hf : Continuous f) (n G : ℕ) :
    Measurable (gridMinOf (n := n) f G) := by
  classical
  exact Measurable.iInf fun B => Measurable.ite (fit_measurable hf n G B.1)
    (measurable_occupied n B.1) measurable_const

theorem gridMax_measurable (hf : Continuous f) (n G : ℕ) :
    Measurable (gridMaxOf (n := n) f G) := by
  classical
  exact Measurable.iSup fun B => Measurable.ite (fit_measurable hf n G B.1)
    (measurable_occupied n B.1) measurable_const

end OracleCount.GridGeneral
