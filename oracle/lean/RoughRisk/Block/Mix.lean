module

public import RoughRisk.Block.Cut

/-! # Good and bad blocks

A block is bad if its best mesh partition has a scaled risk above κ. Good blocks take the best mesh
partition, and bad blocks are cut at equal bias. The cost is the sum of the block risks, cut off at
κ, and 2M for every bin with the full bias (`mix_fits`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk

variable {f : ℝ → ℝ} {M κ : ℝ} {n m N J : ℕ}

/-- The best mesh partition of one block. -/
theorem mesh_fit (h : BDens f M) (hn : 0 < n) (hm : 0 < m) (hJ : J < N) :
    Fits (iidLaw (densLaw f) n) f ((J:ℝ)/N) (((J:ℝ)+1)/N) (blockRisk f n N m J) := by
  have hN := (Nat.zero_le J).trans_lt hJ
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have key (X : Fin n → ℝ) : ∃ C, Patch (fun _ => True) ((J:ℝ)/N) (((J:ℝ)+1)/N) C ∧
      lossOf f X C = blockOpt f X N m J / n := by
    obtain ⟨C, hC, hl⟩ := opt_patch f X hN hm J m
    rw [node_first, node_end N J hm] at hC
    refine ⟨C, hC, ?_⟩
    change _ = blockOpt f X N m J at hl
    rw [← hl, mul_div_cancel_left₀ _ hn']
  choose C hC hl using key
  refine ⟨C, ae_of_all _ hC, ?_, ?_⟩
  · simp only [hl]; exact (h.opt_integrable hn hm hJ).div_const _
  · simp only [hl]
    rw [integral_div, mul_div_cancel₀ _ hn', blockRisk]

/-- The bad blocks. -/
def bad (f : ℝ → ℝ) (n N m : ℕ) (κ : ℝ) : Finset ℕ :=
  {J ∈ Finset.range N | κ < blockRisk f n N m J}

/-- There are few bad blocks. -/
theorem bad_card (f : ℝ → ℝ) (n N m : ℕ) (hκ : 0 ≤ κ) :
    (bad f n N m κ).card * κ ≤ ∑ J ∈ Finset.range N, min (blockRisk f n N m J) κ := by
  rw [← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _ κ fun J hJ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun J _ _ =>
      le_min (blockRisk_nonneg _ _ _ _ _) hκ)
  exact le_min (Finset.mem_filter.mp hJ).2.le le_rfl

/-- **Good and bad blocks together.** S is the family of the bins with the full bias. -/
theorem mix_fits (h : BDens f M) (hn : 0 < n) (hm : 0 < m) (hN : 0 < N) (hκ : 2*M ≤ κ) :
    ∃ S, Family S ∧ len S ≤ (bad f n N m κ).card / N ∧ (∀ I ∈ S, M/n ≤ bias f I.1 I.2) ∧
      Fits (iidLaw (densLaw f) n) f 0 1
        (∑ J ∈ Finset.range N, min (blockRisk f n N m J) κ + 2*M*S.card) := by
  classical
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hle (J : ℕ) : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
  have key (J : ℕ) : ∃ S : Finset (ℝ × ℝ), J < N → (∀ I ∈ S, (J:ℝ)/N ≤ I.1 ∧ I.1 < I.2 ∧
      I.2 ≤ ((J:ℝ)+1)/N ∧ M/n ≤ bias f I.1 I.2) ∧
      (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun I => Ioc I.1 I.2) ∧
      len S ≤ ((J:ℝ)+1)/N - (J:ℝ)/N ∧
      Fits (iidLaw (densLaw f) n) f ((J:ℝ)/N) (((J:ℝ)+1)/N) (2*M*(S.card+1)) := by
    by_cases hJ : J < N
    · obtain ⟨S, hS⟩ := cut_equal h hn (block_end_le hJ) (by positivity) (hle J)
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => absurd h hJ⟩
  choose S hS using key
  have hB {J : ℕ} (hJ : J ∈ bad f n N m κ) : J < N :=
    Finset.mem_range.mp (Finset.mem_filter.mp hJ).1
  -- bins of different blocks are disjoint
  have hlt {J K : ℕ} (hJ : J ∈ bad f n N m κ) (hK : K ∈ bad f n N m κ) (hJK : J < K)
      {I I' : ℝ × ℝ} (hI : I ∈ S J) (hI' : I' ∈ S K) : Disjoint (Ioc I.1 I.2) (Ioc I'.1 I'.2) := by
    have h1 : ((J:ℝ)+1)/N ≤ (K:ℝ)/N := by gcongr; exact_mod_cast hJK
    have h2 := ((hS J (hB hJ)).1 I hI).2.2.1
    have h3 := ((hS K (hB hK)).1 I' hI').1
    exact disjoint_left.mpr fun x hx hy => (hx.2.trans (h2.trans (h1.trans h3))).not_gt hy.1
  have hne {J K : ℕ} (hJ : J ∈ bad f n N m κ) (hK : K ∈ bad f n N m κ) (hJK : J ≠ K)
      {I I' : ℝ × ℝ} (hI : I ∈ S J) (hI' : I' ∈ S K) : Disjoint (Ioc I.1 I.2) (Ioc I'.1 I'.2) := by
    rcases hJK.lt_or_gt with h1 | h1
    · exact hlt hJ hK h1 hI hI'
    · exact (hlt hK hJ h1 hI' hI).symm
  have hdis : ((bad f n N m κ : Finset ℕ) : Set ℕ).PairwiseDisjoint S := fun J hJ K hK hJK =>
    Finset.disjoint_left.mpr fun I hI hI' => by
      have h1 := hne hJ hK hJK hI hI'
      rw [disjoint_self, bot_eq_empty, Ioc_eq_empty_iff] at h1
      exact h1 ((hS J (hB hJ)).1 I hI).2.1
  refine ⟨(bad f n N m κ).biUnion S, ⟨fun I hI => ?_, ?_⟩, ?_, fun I hI => ?_, ?_⟩
  · obtain ⟨J, hJ, hI⟩ := Finset.mem_biUnion.mp hI
    obtain ⟨b1, b2, b3, _⟩ := (hS J (hB hJ)).1 I hI
    exact ⟨(by positivity : 0 ≤ (J:ℝ)/N).trans b1, b2, b3.trans (block_end_le (hB hJ))⟩
  · intro I hI I' hI' hII
    obtain ⟨J, hJ, hI⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hI)
    obtain ⟨K, hK, hI'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hI')
    by_cases hJK : J = K
    · subst hJK; exact (hS J (hB hJ)).2.1 hI hI' hII
    · exact hne hJ hK hJK hI hI'
  · rw [len, Finset.sum_biUnion hdis, div_eq_mul_one_div, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun J hJ => ((hS J (hB hJ)).2.2.1).trans_eq ?_
    ring
  · obtain ⟨J, hJ, hI⟩ := Finset.mem_biUnion.mp hI
    exact ((hS J (hB hJ)).1 I hI).2.2.2
  · have h1 := fits_blocks (N := N) (Nat.zero_le N) (c := fun J => min (blockRisk f n N m J) κ +
      if J ∈ bad f n N m κ then 2*M*((S J).card:ℝ) else 0) (P := iidLaw (densLaw f) n) (f := f)
      fun J _ hJ => by
        by_cases hb : J ∈ bad f n N m κ
        · refine (hS J hJ).2.2.2.mono ?_
          rw [ite_eq_left hb, min_eq_right (Finset.mem_filter.mp hb).2.le]
          linarith
        · refine (mesh_fit h hn hm hJ).mono ?_
          have h2 : blockRisk f n N m J ≤ κ := not_lt.mp fun h3 =>
            hb (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJ, h3⟩)
          rw [ite_eq_right hb, min_eq_left h2, add_zero]
    rw [Nat.cast_zero, zero_div, div_self hN'.ne', ← Finset.range_eq_Ico,
      Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr
        fun J hJ => Finset.mem_range.mpr (hB hJ)] at h1
    refine h1.mono (le_of_eq ?_)
    rw [Finset.card_biUnion hdis, Nat.cast_sum, Finset.mul_sum]

end OracleCount.RoughRisk
