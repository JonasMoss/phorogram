module

public import TameRisk.Fixed.Cut

/-! # The blocks together, for bins fixed before the data

A block takes its best partition into at most M equal bins, or it is cut by `cut_block`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Fixed
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk SquareRisk SquareRisk.Block

variable {f : ℝ → ℝ} {n N m M J : ℕ}

/-- The cost of m equal bins in block J of N. -/
def eqCost (f : ℝ → ℝ) (n N J m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, cost f n (node N m J i) (node N m J (i+1))

/-- The least cost of at most M+1 equal bins. -/
def eqRisk (f : ℝ → ℝ) (n N M J : ℕ) : ℝ :=
  (Finset.range (M+1)).inf' Finset.nonempty_range_add_one fun m => eqCost f n N J (m+1)

variable (h : LDens f)
include h

theorem cost_nonneg {l r : ℝ} (hlr : l ≤ r) : 0 ≤ cost f n l r :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg n) (bias_nonneg hlr)) (h.height_nonneg hlr)

theorem eqRisk_nonneg (n N M J : ℕ) : 0 ≤ eqRisk f n N M J :=
  (Finset.le_inf'_iff _ _).mpr fun m _ => Finset.sum_nonneg fun i _ =>
    cost_nonneg h (node_mono N (m+1) J i.le_succ)

omit h in
theorem eq_patch (hN : 0 < N) (hm : 0 < m) (J j : ℕ) :
    Costs f n (node N m J 0) (node N m J j)
      (∑ i ∈ Finset.range j, cost f n (node N m J i) (node N m J (i+1))) := by
  induction j with
  | zero => exact ⟨∅, patch_empty _, by simp⟩
  | succ j ih =>
    rw [Finset.sum_range_succ]
    exact ih.join (bin_cost (node_strict hN hm J j.lt_succ_self)) (node_mono N m J j.zero_le)
      (node_mono N m J j.le_succ)

omit h in
/-- The best equal bins of one block. -/
theorem eq_fit (hN : 0 < N) (M J : ℕ) :
    Costs f n ((J:ℝ)/N) (((J:ℝ)+1)/N) (eqRisk f n N M J) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (M+1))
    Finset.nonempty_range_add_one fun m => eqCost f n N J (m+1)
  have h1 := eq_patch (f := f) (n := n) hN m.succ_pos J (m+1)
  rw [node_first, node_end N J m.succ_pos] at h1
  rw [eqRisk, hm]; exact h1

/-- **The blocks together.** Those in U are cut by Lemma 2. -/
theorem mix_costs (hn : 0 < n) (hN : 0 < N) {U : Finset ℕ}
    (hU : U ⊆ Finset.range N) : ∃ S, Family S ∧
      (∀ I ∈ S, ∃ J ∈ U, (J:ℝ)/N ≤ I.1 ∧ I.2 ≤ ((J:ℝ)+1)/N) ∧
      Costs f n 0 1 (∑ J ∈ Finset.range N \ U, eqRisk f n N M J +
        12 * (n:ℝ)^(1/3:ℝ) * rough (sq f) S + 3 * N) := by
  classical
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hlt (J : ℕ) : (J:ℝ)/N < ((J:ℝ)+1)/N := by gcongr; linarith
  have hB {J : ℕ} (hJ : J ∈ U) : J < N := Finset.mem_range.mp (hU hJ)
  have key (J : ℕ) : ∃ S : Finset (ℝ × ℝ), J < N →
      (∀ I ∈ S, (J:ℝ)/N ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ ((J:ℝ)+1)/N) ∧
      (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun I => Ioc I.1 I.2) ∧
      Costs f n ((J:ℝ)/N) (((J:ℝ)+1)/N) (12 * (n:ℝ)^(1/3:ℝ) *
        rough (sq f) S + 2 * height f ((J:ℝ)/N) (((J:ℝ)+1)/N) + 1) := by
    by_cases hJ : J < N
    · obtain ⟨S, hS⟩ := cut_block h hn (by positivity) (hlt J) (block_end_le hJ) one_pos
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => absurd h hJ⟩
  choose S hS using key
  -- bins of different blocks are disjoint
  have hne {J K : ℕ} (hJ : J ∈ U) (hK : K ∈ U) (hJK : J ≠ K) {I I' : ℝ × ℝ} (hI : I ∈ S J)
      (hI' : I' ∈ S K) : Disjoint (Ioc I.1 I.2) (Ioc I'.1 I'.2) := by
    wlog h1 : J < K generalizing J K I I'
    · exact (this hK hJ hJK.symm hI' hI (lt_of_le_of_ne (not_lt.mp h1) hJK.symm)).symm
    have h1 : ((J:ℝ)+1)/N ≤ (K:ℝ)/N := by gcongr; exact_mod_cast h1
    have h2 := ((hS J (hB hJ)).1 I hI).2.2
    have h3 := ((hS K (hB hK)).1 I' hI').1
    exact disjoint_left.mpr fun x hx hy => (hx.2.trans (h2.trans (h1.trans h3))).not_gt hy.1
  have hdis : (U : Set ℕ).PairwiseDisjoint S := fun J hJ K hK hJK =>
    Finset.disjoint_left.mpr fun I hI hI' => by
      have h1 := hne hJ hK hJK hI hI'
      rw [disjoint_self, bot_eq_empty, Ioc_eq_empty_iff] at h1
      exact h1 ((hS J (hB hJ)).1 I hI).2.1
  refine ⟨U.biUnion S, ⟨fun I hI => ?_, ?_⟩, fun I hI => ?_, ?_⟩
  · obtain ⟨J, hJ, hI⟩ := Finset.mem_biUnion.mp hI
    obtain ⟨b1, b2, b3⟩ := (hS J (hB hJ)).1 I hI
    exact ⟨(by positivity : 0 ≤ (J:ℝ)/N).trans b1, b2, b3.trans (block_end_le (hB hJ))⟩
  · intro I hI I' hI' hII
    obtain ⟨J, hJ, hI⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hI)
    obtain ⟨K, hK, hI'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hI')
    by_cases hJK : J = K
    · subst hJK; exact (hS J (hB hJ)).2.1 hI hI' hII
    · exact hne hJ hK hJK hI hI'
  · obtain ⟨J, hJ, hI⟩ := Finset.mem_biUnion.mp hI
    exact ⟨J, hJ, ((hS J (hB hJ)).1 I hI).1, ((hS J (hB hJ)).1 I hI).2.2⟩
  · let H (J : ℕ) : ℝ := height f ((J:ℝ)/N) (((J:ℝ)+1)/N)
    have hH (J : ℕ) : 0 ≤ H J := h.height_nonneg (hlt J).le
    have h1 := costs_blocks (N := N) (Nat.zero_le N) (c := fun J => (if J ∈ U then
      12 * (n:ℝ)^(1/3:ℝ) * rough (sq f) (S J) else eqRisk f n N M J) + (2 * H J + 1)) (f := f) (n := n) fun J _ hJ => by
        by_cases hb : J ∈ U
        · rw [ite_eq_left hb, ← add_assoc]; exact (hS J hJ).2.2
        · rw [ite_eq_right hb]
          exact (eq_fit hN M J).mono (by linarith [hH J])
    rw [Nat.cast_zero, zero_div, div_self hN'.ne', ← Finset.range_eq_Ico,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h.height_sum hN,
      Finset.sum_const, Finset.card_range, nsmul_one, ← Finset.sum_sdiff hU] at h1
    refine h1.mono (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun J hJ => ite_eq_right (Finset.mem_sdiff.mp hJ).2,
      Finset.sum_congr rfl fun J hJ => ite_eq_left hJ, ← Finset.mul_sum, rough,
      Finset.sum_biUnion hdis]
    simp only [rough]; ring

end OracleCount.TameRisk.Fixed
