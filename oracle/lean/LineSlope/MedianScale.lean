module

public import LineSlope.Transfer

/-! # A scale from the sample

`medianLevel X` is the least k such that at least half of the pairs of observations are within 2^k of
each other, so 2^k is the median distance between two observations, rounded up to a power of 2.
`median_tight`: for a density in H¹(ℝ) it stays in a fixed finite set, up to a probability that is
exponentially small. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk FrequencyRule
variable {f : ℝ → ℝ} {n m : ℕ} {X : Fin n → ℝ} {r : ℝ} {j k : ℤ}

open Classical in
/-- The number of ordered pairs of different observations at distance at most r. -/
def closePairs (r : ℝ) (X : Fin n → ℝ) : ℕ :=
  ∑ a, (Finset.univ.filter fun b => b ≠ a ∧ |X a - X b| ≤ r).card

/-- At least half of the pairs are at distance at most 2^j. -/
def MostClose (j : ℤ) (X : Fin n → ℝ) : Prop := n * (n - 1) ≤ 2 * closePairs (2 ^ j) X

/-- The least k such that at least half of the pairs are at distance at most 2^k. -/
def medianLevel (X : Fin n → ℝ) : ℤ := sInf {j | MostClose j X}

theorem closePairs_mono (X : Fin n → ℝ) : Monotone fun r => closePairs r X := by
  classical
  intro r s hrs
  exact Finset.sum_le_sum fun a _ => Finset.card_le_card fun b hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ⟨hb.1, hb.2.trans hrs⟩

theorem MostClose.mono (h : MostClose j X) (hjk : j ≤ k) : MostClose k X :=
  h.trans (Nat.mul_le_mul_left 2 (closePairs_mono X (zpow_le_zpow_right₀ (by norm_num) hjk)))

theorem exists_mostClose (X : Fin n → ℝ) : ∃ j, MostClose j X := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ a b, |X a - X b| ≤ M := by
    obtain ⟨M, hM⟩ := exists_nat_ge (∑ a, ∑ b, |X a - X b|)
    refine ⟨M, fun a b => le_trans ?_ hM⟩
    exact (Finset.single_le_sum (f := fun b => |X a - X b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, |X a - X b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  refine ⟨M, ?_⟩
  have h1 : closePairs ((2:ℝ) ^ (M:ℤ)) X = n * (n - 1) := by
    have h2 (a : Fin n) : (Finset.univ.filter fun b => b ≠ a ∧ |X a - X b| ≤ (2:ℝ) ^ (M:ℤ)) =
        Finset.univ.erase a := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        and_iff_left_iff_imp]
      intro _
      rw [zpow_natCast]
      exact (hM a b).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    unfold closePairs
    rw [Finset.sum_congr rfl fun a _ => congrArg Finset.card (h2 a)]
    simp
  rw [MostClose, h1]; omega

/-- The level is attained, or all levels are allowed and it is 0. -/
theorem medianLevel_spec (X : Fin n → ℝ) :
    ((∀ j, MostClose j X) ∧ medianLevel X = 0) ∨
      (MostClose (medianLevel X) X ∧ ¬ MostClose (medianLevel X - 1) X) := by
  by_cases h : ∀ j, MostClose j X
  · refine Or.inl ⟨h, ?_⟩
    have : {j | MostClose j X} = univ := eq_univ_of_forall h
    rw [medianLevel, this]
    refine Int.csInf_of_not_bddBelow fun ⟨b, hb⟩ => ?_
    have := hb (mem_univ (b - 1)); omega
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hb : BddBelow {j | MostClose j X} :=
      ⟨i, fun j hj => le_of_not_gt fun hlt => hi (MostClose.mono hj hlt.le)⟩
    refine Or.inr ⟨Int.csInf_mem (s := {j | MostClose j X}) (exists_mostClose X) hb, fun h1 => ?_⟩
    have := csInf_le hb h1
    change medianLevel X ≤ medianLevel X - 1 at this
    omega

theorem measurable_mostClose (j : ℤ) : MeasurableSet {X : Fin n → ℝ | MostClose j X} := by
  classical
  have h1 : Measurable fun X : Fin n → ℝ => closePairs (2 ^ j) X := by
    unfold closePairs
    refine Finset.measurable_fun_sum _ fun a _ => ?_
    simp_rw [Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun b _ => Measurable.ite ?_ measurable_const measurable_const
    suffices h3 : Measurable fun X : Fin n → ℝ => |X a - X b| from
      (MeasurableSet.const (b ≠ a)).inter (measurableSet_le h3 measurable_const)
    have h2 : Measurable fun X : Fin n → ℝ => X a - X b :=
      (measurable_pi_apply (X := fun _ : Fin n => ℝ) a).sub
        (measurable_pi_apply (X := fun _ : Fin n => ℝ) b)
    exact continuous_abs.measurable.comp h2
  exact measurableSet_le measurable_const (h1.const_mul 2)

theorem measurable_medianLevel : Measurable (medianLevel (n := n)) := by
  refine measurable_to_countable' fun j => ?_
  have hU : MeasurableSet {X : Fin n → ℝ | ∀ j, MostClose j X} := by
    rw [ofPred_forall]; exact MeasurableSet.iInter fun j => measurable_mostClose j
  have e : medianLevel (n := n) ⁻¹' {j} = ({X | ∀ j, MostClose j X} ∩ {_X | j = 0}) ∪
      ({X | MostClose j X} \ {X | MostClose (j - 1) X}) := by
    ext X
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro rfl
      rcases medianLevel_spec X with h | h
      · exact Or.inl ⟨h.1, h.2⟩
      · exact Or.inr h
    · rintro (⟨h1, rfl⟩ | ⟨h1, h2⟩)
      · rcases medianLevel_spec X with h | h
        · exact h.2
        · exact (h.2 (h1 _)).elim
      · rcases medianLevel_spec X with h | h
        · exact (h2 (h.1 _)).elim
        · have h3 : ¬ medianLevel X ≤ j - 1 := fun h3 => h2 (h.1.mono h3)
          have h4 : ¬ j ≤ medianLevel X - 1 := fun h4 => h.2 (h1.mono h4)
          omega
  rw [e]
  exact (hU.inter (MeasurableSet.const _)).union
    ((measurable_mostClose j).diff (measurable_mostClose (j - 1)))

/-! ### Counts in a set -/

open Classical in
/-- The number of observations in A. -/
def countIn (A : Set ℝ) (X : Fin n → ℝ) : ℕ := (Finset.univ.filter fun i => X i ∈ A).card

/-- Many observations in a set of small probability are unlikely. -/
theorem count_prob (P : Measure ℝ) [IsProbabilityMeasure P] (A : Set ℝ) (n m : ℕ) :
    sampleLaw n P {X | m ≤ countIn A X} ≤ 2 ^ n * P A ^ m := by
  classical
  let R (S : Finset (Fin n)) : Set (Fin n → ℝ) := univ.pi fun i => if i ∈ S then A else univ
  have h1 : {X : Fin n → ℝ | m ≤ countIn A X} ⊆
      ⋃ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), R S := by
    intro X hX
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (show m ≤ (Finset.univ.filter
      fun i => X i ∈ A).card from hX)
    refine mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, fun i _ => ?_⟩
    by_cases hi : i ∈ S
    · simp only [hi, ite_true]; exact (Finset.mem_filter.mp (hS hi)).2
    · simp [hi]
  have h2 (S : Finset (Fin n)) : sampleLaw n P (R S) = P A ^ S.card := by
    rw [sampleLaw, Measure.pi_pi]
    simp only [apply_ite P, measure_univ]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 2; ext; simp
  calc _ ≤ ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), sampleLaw n P (R S) :=
        (measure_mono h1).trans (measure_biUnion_finset_le _ _)
    _ = ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), P A ^ m :=
        Finset.sum_congr rfl fun S hS => by rw [h2, (Finset.mem_powersetCard.mp hS).2]
    _ = (n.choose m : ℝ≥0∞) * P A ^ m := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast Nat.choose_le_two_pow n m

/-- Two cells of length 2r. -/
def pairCell (r : ℝ) (i : ℤ) : Set ℝ := {x | ⌊x / (2 * r)⌋ = i ∨ ⌊x / (2 * r)⌋ = i + 1}

/-- If half of the pairs are at distance r, one pair of cells has half of the observations. -/
theorem close_cell (hr : 0 < r) (hn : 1 ≤ n) (h : n * (n - 1) ≤ 2 * closePairs r X) :
    ∃ i, (n + 1) / 2 ≤ countIn (pairCell r i) X := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, n - 1 ≤ 2 * (Finset.univ.filter fun b => b ≠ a ∧ |X a - X b| ≤ r).card := by
    by_contra hc
    push Not at hc
    have h1 : ∑ a, 2 * (Finset.univ.filter fun b => b ≠ a ∧ |X a - X b| ≤ r).card <
        ∑ _a : Fin n, (n - 1) := Finset.sum_lt_sum_of_nonempty
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun a _ => hc a
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact absurd h (not_le.mpr h1)
  refine ⟨⌊(X a - r) / (2 * r)⌋, ?_⟩
  have h2 : insert a (Finset.univ.filter fun b => b ≠ a ∧ |X a - X b| ≤ r) ⊆
      Finset.univ.filter fun b => X b ∈ pairCell r ⌊(X a - r) / (2 * r)⌋ := by
    have key (x : ℝ) (hx : |X a - x| ≤ r) : x ∈ pairCell r ⌊(X a - r) / (2 * r)⌋ := by
      have h3 := abs_le.mp hx
      have h4 : (X a - r) / (2 * r) ≤ x / (2 * r) := by gcongr; linarith
      have h5 : x / (2 * r) ≤ (X a - r) / (2 * r) + 1 := by
        rw [div_add_one (by positivity)]; gcongr; linarith
      have h6 := Int.floor_mono h4
      have h7 := Int.floor_mono h5
      rw [Int.floor_add_one] at h7
      simp only [pairCell, mem_ofPred_eq]; omega
    intro b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, key _ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simpa using hr.le
    · exact (Finset.mem_filter.mp hb).2.2
  have h3 := Finset.card_le_card h2
  rw [Finset.card_insert_of_notMem (by simp)] at h3
  unfold countIn
  omega

/-- If less than half of the pairs are at distance r, a quarter of the observations is far out. -/
theorem far_count (hn : 4 ≤ n) (h : ¬ n * (n - 1) ≤ 2 * closePairs r X) :
    (n + 3) / 4 ≤ countIn {x | r / 2 < |x|} X := by
  classical
  by_contra hc
  refine h ?_
  set O := Finset.univ.filter fun i => X i ∈ {x : ℝ | r / 2 < |x|}
  have hO : countIn {x | r / 2 < |x|} X = O.card := rfl
  set I := Finset.univ.filter fun i => ¬ X i ∈ {x : ℝ | r / 2 < |x|}
  have hs : O.card + I.card = n := by
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => X i ∈ {x : ℝ | r / 2 < |x|})
    rw [Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have h1 : I.card * (I.card - 1) ≤ closePairs r X := by
    calc I.card * (I.card - 1) = ∑ a ∈ I, (I.erase a).card := by
          rw [Finset.sum_congr rfl fun a ha => Finset.card_erase_of_mem ha, Finset.sum_const,
            smul_eq_mul]
      _ ≤ ∑ a ∈ I, (Finset.univ.filter fun b => b ≠ a ∧ |X a - X b| ≤ r).card := by
          refine Finset.sum_le_sum fun a ha => Finset.card_le_card fun b hb => ?_
          have h2 := Finset.mem_erase.mp hb
          have h3 := (Finset.mem_filter.mp ha).2
          have h4 := (Finset.mem_filter.mp h2.2).2
          simp only [mem_ofPred_eq, not_lt] at h3 h4
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1, (abs_sub _ _).trans (by linarith)⟩
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 h1)
  have h5 : 3 * n < 4 * I.card := by omega
  obtain ⟨c, hc'⟩ : ∃ c, I.card = c + 1 := ⟨I.card - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  rw [hc', hd, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have h6 : 3 * (d + 1) < 4 * (c + 1) := by rw [← hc', ← hd]; exact h5
  have h7 : 3 ≤ d := by omega
  nlinarith

/-! ### Probabilities -/

theorem cell_total (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℝ) :
    ∑' i, P (pairCell r i) ≤ 2 := by
  let D (i : ℤ) : Set ℝ := {x | ⌊x / (2 * r)⌋ = i}
  have hm (i : ℤ) : MeasurableSet (D i) :=
    (Int.measurable_floor.comp (measurable_id.div_const (2 * r))) (measurableSet_singleton i)
  have hd : Pairwise (Function.onFun Disjoint D) := fun i j hij =>
    disjoint_left.mpr fun x h1 h2 => hij (h1.symm.trans h2)
  have h1 : ∑' i, P (D i) ≤ 1 := by
    rw [← measure_iUnion hd hm]; exact prob_le_one
  have h2 : ∑' i, P (D (i + 1)) = ∑' i, P (D i) := (Equiv.addRight (1:ℤ)).tsum_eq fun i => P (D i)
  calc ∑' i, P (pairCell r i) ≤ ∑' i, (P (D i) + P (D (i + 1))) :=
        tsum_le_tsum fun i => measure_union_le (D i) (D (i + 1))
    _ = ∑' i, P (D i) + ∑' i, P (D (i + 1)) := tsum_add
    _ ≤ 1 + 1 := add_le_add h1 (h2.trans_le h1)
    _ = 2 := one_add_one_eq_two

theorem cell_prob (h : LineH1 f) (hr : 0 < r) (i : ℤ) :
    tailLaw f (pairCell r i) ≤ ENNReal.ofReal (supBound f * (4 * r)) := by
  have h1 : pairCell r i ⊆ Ico (i * (2 * r)) ((i + 2) * (2 * r)) := by
    have h2 : 0 < 2 * r := by positivity
    rintro x (hx | hx) <;> rw [Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2] at hx <;>
      push_cast at hx <;> constructor <;> nlinarith [hx.1, hx.2]
  refine (measure_mono h1).trans ?_
  rw [tailLaw, withDensity_apply _ measurableSet_Ico]
  calc _ ≤ ∫⁻ _ in Ico (i * (2 * r)) ((i + 2) * (2 * r)), ENNReal.ofReal (supBound f) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans ((slopePair h).bound x))
    _ = _ := by
        have h3 : 0 ≤ supBound f := (abs_nonneg _).trans ((slopePair h).bound 0)
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul h3]
        congr 1; ring

theorem close_prob (h : LineH1 f) (hn : 1 ≤ n) (j : ℤ) :
    sampleLaw n (tailLaw f) {X | MostClose j X} ≤
      2 ^ n * (2 * ENNReal.ofReal (supBound f * (4 * 2 ^ j)) ^ ((n + 1) / 2 - 1)) := by
  have := h.density.prob
  have hr : (0:ℝ) < 2 ^ j := by positivity
  set q := ENNReal.ofReal (supBound f * (4 * 2 ^ j))
  obtain ⟨l, hl⟩ : ∃ l, (n + 1) / 2 = l + 1 := ⟨(n + 1) / 2 - 1, by omega⟩
  have h1 : {X : Fin n → ℝ | MostClose j X} ⊆
      ⋃ i, {X | (n + 1) / 2 ≤ countIn (pairCell (2 ^ j) i) X} := fun X hX =>
    mem_iUnion.mpr (close_cell hr hn hX)
  calc _ ≤ ∑' i, sampleLaw n (tailLaw f) {X | (n + 1) / 2 ≤ countIn (pairCell (2 ^ j) i) X} :=
        (measure_mono h1).trans (measure_iUnion_le _)
    _ ≤ ∑' i, 2 ^ n * (q ^ l * tailLaw f (pairCell (2 ^ j) i)) := by
        refine tsum_le_tsum fun i => (count_prob _ _ _ _).trans ?_
        rw [hl, pow_succ]
        gcongr
        exact cell_prob h hr i
    _ = 2 ^ n * (q ^ l * ∑' i, tailLaw f (pairCell (2 ^ j) i)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ 2 ^ n * (q ^ l * 2) := by gcongr; exact cell_total _ _
    _ = _ := by rw [hl, Nat.add_sub_cancel, mul_comm (q ^ l)]

theorem far_tail (P : Measure ℝ) [IsProbabilityMeasure P] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, P {x | (2:ℝ) ^ (K:ℤ) / 2 < |x|} ≤ ε := by
  have hanti : Antitone fun K : ℕ => {x : ℝ | (2:ℝ) ^ (K:ℤ) / 2 < |x|} := by
    intro K L hKL x hx
    refine lt_of_le_of_lt ?_ (show (2:ℝ) ^ (L:ℤ) / 2 < |x| from hx)
    have : (2:ℝ) ^ (K:ℤ) ≤ 2 ^ (L:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hKL)
    linarith
  have h1 := tendsto_measure_iInter_atTop (μ := P) (fun K => (measurableSet_lt measurable_const
    continuous_abs.measurable).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ K : ℕ, {x : ℝ | (2:ℝ) ^ (K:ℤ) / 2 < |x|} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * |x|) (by norm_num : (1:ℝ) < 2)
    have := mem_iInter.mp hx K
    simp only [mem_ofPred_eq, zpow_natCast] at this
    linarith
  rw [h2, measure_empty] at h1
  exact eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp h1 ε hε)

/-- One term of the bound for small scales. -/
theorem term_bound {M : ℝ} {A K t : ℕ} (hM0 : 0 ≤ M) (hM : 4 * M ≤ 2 ^ A) (hK : A + 8 ≤ K) (hn : 6 ≤ n) :
    (1 + (2:ℝ) ^ (K + 1 + t)) * (2 ^ n * (2 * (M * (4 * 2 ^ (-((K:ℤ) + 1 + t)))) ^ ((n + 1) / 2 - 1))) ≤
      2 ^ (K + 11) * (1/2) ^ n * (1/2) ^ t := by
  set l := (n + 1) / 2 - 1
  have h1 : M * (4 * 2 ^ (-((K:ℤ) + 1 + t))) ≤ (1/2) ^ (8 + t) := by
    have e : (2:ℝ) ^ (-((K:ℤ) + 1 + t)) = (1/2) ^ (K + 1 + t) := by
      rw [zpow_neg, one_div, inv_pow]; norm_cast
    calc _ = 4 * M * (1/2) ^ (K + 1 + t) := by rw [e]; ring
      _ ≤ 2 ^ A * (1/2) ^ (A + 8 + t) := mul_le_mul hM (pow_le_pow_of_le_one (by norm_num)
          (by norm_num) (by omega)) (by positivity) (by positivity)
      _ = (2 * (1/2)) ^ A * (1/2) ^ (8 + t) := by rw [mul_pow, add_assoc, pow_add (1/2:ℝ) A]; ring
      _ = _ := by norm_num
  have h2 : (M * (4 * 2 ^ (-((K:ℤ) + 1 + t)))) ^ l ≤ (1/2) ^ (4 * n - 8 + 2 * t) := by
    refine (pow_le_pow_left₀ (by positivity) h1 l).trans ?_
    rw [← pow_mul]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have h3 : 2 ≤ l := by omega
    have h4 : 4 * n - 8 ≤ 8 * l := by omega
    nlinarith
  have h5 : 1 + (2:ℝ) ^ (K + 1 + t) ≤ 2 ^ (K + 2 + t) := by
    have : (1:ℝ) ≤ 2 ^ (K + 1 + t) := one_le_pow₀ (by norm_num)
    have e : (2:ℝ) ^ (K + 2 + t) = 2 * 2 ^ (K + 1 + t) := by ring
    rw [e]; linarith
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 6 := ⟨n - 6, by omega⟩
  calc _ ≤ (2:ℝ) ^ (K + 2 + t) * (2 ^ (d + 6) * (2 * (1/2) ^ (4 * (d + 6) - 8 + 2 * t))) := by gcongr
    _ = 2 ^ (K + 11) * (1/2) ^ (d + 6) * (1/2) ^ t * ((1/2) ^ (2 * d + 12)) *
        ((2 * (1/2)) ^ (d + t)) := by
        rw [show 4 * (d + 6) - 8 = 4 * d + 16 by omega, mul_pow]
        ring
    _ ≤ 2 ^ (K + 11) * (1/2) ^ (d + 6) * (1/2) ^ t * 1 * 1 := by
        gcongr
        · exact pow_le_one₀ (by norm_num) (by norm_num)
        · norm_num
    _ = _ := by ring

theorem measurable_weight (K : ℕ) : Measurable (scaleWeight K (medianLevel (n := n))) := by
  have h1 : Measurable fun k : ℤ => if (K:ℤ) < |k| then 1 + (2:ℝ) ^ (-k) else 0 :=
    Measurable.of_discrete
  exact h1.comp measurable_medianLevel

/-- **The median distance is a tight scale.** -/
theorem median_tight (h : LineH1 f) : ScaleTight f fun _ => medianLevel := by
  have := h.density.prob
  have hM0 : 0 ≤ supBound f := (abs_nonneg _).trans ((slopePair h).bound 0)
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (4 * supBound f) (by norm_num : (1:ℝ) < 2)
  obtain ⟨K₀, hK₀⟩ := far_tail (tailLaw f) (ε := ENNReal.ofReal ((1/2) ^ 12)) (by simp)
  set K := max (A + 8) K₀
  have hbound : ∀ n : ℕ, 6 ≤ n → ∫⁻ X, ENNReal.ofReal (scaleWeight K (medianLevel (n := n)) X)
      ∂sampleLaw n (tailLaw f) ≤ ENNReal.ofReal (2 ^ (K + 13) * (1/2) ^ n) := by
    intro n hn
    set μ := sampleLaw n (tailLaw f)
    let c (t : ℕ) : ℝ := 1 + 2 ^ (K + 1 + t)
    let G (t : ℕ) : Set (Fin n → ℝ) := {X | MostClose (-((K:ℤ) + 1 + t)) X}
    let H : Set (Fin n → ℝ) := {X | MostClose (K:ℤ) X}ᶜ
    have hG (t : ℕ) : MeasurableSet (G t) := measurable_mostClose _
    have hH : MeasurableSet H := (measurable_mostClose _).compl
    have hp (X : Fin n → ℝ) : ENNReal.ofReal (scaleWeight K medianLevel X) ≤
        ∑' t, (G t).indicator (fun _ => ENNReal.ofReal (c t)) X + H.indicator (fun _ => 2) X := by
      by_cases hk : (K:ℤ) < |medianLevel X|
      swap
      · rw [scaleWeight, ite_eq_right hk, ENNReal.ofReal_zero]; exact zero_le
      rw [scaleWeight, ite_eq_left hk]
      rcases medianLevel_spec X with h1 | h1
      · rw [h1.2] at hk; simp at hk; omega
      rcases lt_abs.mp hk with h2 | h2
      · have h3 : X ∈ H := fun h3 => h1.2 (MostClose.mono h3 (by omega))
        rw [indicator_of_mem h3]
        refine le_trans ?_ le_add_self
        rw [← ENNReal.ofReal_ofNat 2]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (2:ℝ) ^ (-medianLevel X) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        linarith
      · obtain ⟨t, ht⟩ : ∃ t : ℕ, -medianLevel X = (K:ℤ) + 1 + t :=
          ⟨(-medianLevel X - (K + 1)).toNat, by omega⟩
        have h3 : X ∈ G t := by
          change MostClose _ X
          rw [← ht, neg_neg]; exact h1.1
        refine le_trans ?_ le_self_add
        refine le_trans (le_of_eq ?_) (le_tsum _ t)
        rw [indicator_of_mem h3, ht]
        simp only [c]; norm_cast
    have hs : Summable fun t : ℕ => 2 ^ (K + 11) * (1/2:ℝ) ^ n * (1/2) ^ t :=
      summable_geometric_two.mul_left _
    have b1 : ∑' t, ENNReal.ofReal (c t) * μ (G t) ≤ ENNReal.ofReal (2 ^ (K + 12) * (1/2) ^ n) := by
      calc _ ≤ ∑' t : ℕ, ENNReal.ofReal (2 ^ (K + 11) * (1/2:ℝ) ^ n * (1/2) ^ t) := by
            refine tsum_le_tsum fun t => ?_
            refine (mul_le_mul_right (close_prob h (by omega : 1 ≤ n) _) _).trans ?_
            have hq : 0 ≤ supBound f * (4 * 2 ^ (-((K:ℤ) + 1 + t))) := by positivity
            rw [← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (term_bound hM0 hA.le (le_max_left _ _) hn)
        _ = _ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) hs, tsum_mul_left,
              tsum_geometric_two]
            congr 1; ring
    have b2 : 2 * μ H ≤ ENNReal.ofReal (2 ^ (K + 12) * (1/2) ^ n) := by
      have h1 : H ⊆ {X | (n + 3) / 4 ≤ countIn {x | (2:ℝ) ^ (K:ℤ) / 2 < |x|} X} :=
        fun X hX => far_count (by omega) hX
      have h2 := (measure_mono h1).trans (count_prob (tailLaw f) _ n _)
      have h3 := hK₀ K (le_max_right _ _)
      calc 2 * μ H ≤ 2 * (2 ^ n * ENNReal.ofReal ((1/2) ^ 12) ^ ((n + 3) / 4)) := by
            gcongr; exact h2.trans (by gcongr)
        _ = ENNReal.ofReal (2 * (2 ^ n * ((1/2) ^ 12) ^ ((n + 3) / 4))) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h4 : (((1:ℝ)/2) ^ 12) ^ ((n + 3) / 4) ≤ (1/2) ^ (2 * n) := by
              rw [← pow_mul]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have h5 : (2:ℝ) ≤ 2 ^ (K + 12) := le_self_pow₀ (by norm_num) (by omega)
            calc (2:ℝ) * (2 ^ n * ((1/2) ^ 12) ^ ((n + 3) / 4)) ≤
                2 ^ (K + 12) * (2 ^ n * (1/2) ^ (2 * n)) := by gcongr
              _ = 2 ^ (K + 12) * ((2 * (1/2)) ^ n * (1/2) ^ n) := by rw [mul_pow]; ring
              _ = _ := by norm_num
    calc _ ≤ ∫⁻ X, (∑' t, (G t).indicator (fun _ => ENNReal.ofReal (c t)) X +
          H.indicator (fun _ => 2) X) ∂μ := lintegral_mono hp
      _ = ∑' t, ENNReal.ofReal (c t) * μ (G t) + 2 * μ H := by
          rw [lintegral_add_right _ (measurable_const.indicator hH),
            lintegral_tsum fun t => (measurable_const.indicator (hG t)).aemeasurable,
            lintegral_indicator_const hH]
          simp_rw [lintegral_indicator_const (hG _)]
      _ ≤ _ := (add_le_add b1 b2).trans_eq (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
  refine ⟨K, fun p => ⟨?_, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 6] with n hn
    refine ⟨(measurable_weight K).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (scaleWeight_nonneg K _))).mpr
      ((hbound n hn).trans_lt ENNReal.ofReal_lt_top)
  · have h1 : Tendsto (fun n : ℕ => 2 ^ (K + 13) * ((n:ℝ) ^ p * (1/2) ^ n)) atTop (𝓝 0) := by
      have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one p
        (show |(1/2:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num)).const_mul (2 ^ (K + 13))
      rwa [mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity)
      (integral_nonneg fun X => scaleWeight_nonneg K medianLevel X)) ?_ h1
    filter_upwards [eventually_ge_atTop 6] with n hn
    have h2 : ∫ X, scaleWeight K (medianLevel (n := n)) X ∂sampleLaw n (tailLaw f) ≤
        2 ^ (K + 13) * (1/2) ^ n := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (scaleWeight_nonneg K _))
        (measurable_weight K).aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound n hn)
    calc _ ≤ (n:ℝ) ^ p * (2 ^ (K + 13) * (1/2) ^ n) := by gcongr
      _ = _ := by ring

end OracleCount.LineSlope
