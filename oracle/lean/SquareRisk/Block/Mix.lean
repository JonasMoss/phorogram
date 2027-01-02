module

public import SquareRisk.Block.Cut

/-! # Lemma 2, and the blocks together

`cut_block` is Lemma 2 of the note with the constant 12: a block can be cut at a cost of
12 n^(1/3) times the roughness of f², plus twice its mean height. `mix_fits` cuts the blocks in a
given set U this way and takes the best mesh partition in the others. The mean heights add up to the
number of blocks. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Block
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk

variable {f : ℝ → ℝ} {n N m J : ℕ} {a e s τ R ε : ℝ}

namespace LDens
variable (h : LDens f)
include h

theorem four_mono : Monotone (prim fun x => f x^4) := fun x y hxy => sub_nonneg.mp (by
  have h4 (a b : ℝ) : IntervalIntegrable (fun x => f x^4) volume a b := h.four.intervalIntegrable
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left (h4 _ _) (h4 _ _)]
  exact intervalIntegral.integral_nonneg_of_forall hxy fun x => pow_nonneg (h.nonneg x) 4)

/-- The costs of disjoint full bins. -/
theorem full_sum {S : Finset (ℝ × ℝ)} (hS : FullBins f n τ a e S) (ha : 0 ≤ a) (he : e ≤ 1)
    (hn : 0 < n) (hR : 0 < R) (hs : 0 ≤ s) (hτ : τ ≤ s/n) :
    ∑ I ∈ S, n * bias f I.1 I.2 ≤ 2 * (n:ℝ)^(1/3:ℝ) * rough (sq f) S +
      n * (R*s + prim (fun x => f x^4) 1/R^2) := by
  have hF : Family S := ⟨fun I hI => ⟨ha.trans (hS.sub I hI).1, (hS.sub I hI).2.1,
    (hS.sub I hI).2.2.trans he⟩, hS.disj⟩
  have h1 := hF.sum_mono (w := fun x => R*s*x + prim (fun x => f x^4) x/R^2)
    fun x _ y _ hxy => by
      have := h.four_mono hxy
      dsimp only; gcongr
  have h2 := Finset.sum_le_sum fun I hI =>
    h.full_cost hn (hS.sub I hI).2.1 hR hs hτ (hS.full I hI)
  rw [Finset.sum_add_distrib] at h2
  refine h2.trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)))
  refine (Finset.sum_le_sum fun I _ => le_of_eq ?_).trans (h1.trans_eq ?_)
  · ring
  · simp [prim_zero]

/-- **Lemma 2.** Cutting a block. -/
theorem cut_block (hn : 0 < n) (ha : 0 ≤ a) (hae : a < e) (he : e ≤ 1) (hε : 0 < ε) :
    ∃ S : Finset (ℝ × ℝ), (∀ I ∈ S, a ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ e) ∧
      (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun I => Ioc I.1 I.2) ∧
      Fits (iidLaw (densLaw f) n) f a e
        (12 * (n:ℝ)^(1/3:ℝ) * rough (sq f) S + 2 * height f a e + ε) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set A := prim (fun x => f x^4) 1
  have hA : 0 ≤ A := by simpa [prim_zero] using h.four_mono zero_le_one
  let R := √(12*n*A/ε) + 1
  have hR : 0 < R := by positivity
  have hRA : n * (A/R^2) ≤ ε/12 := by
    have h1 : 12*n*A/ε ≤ R^2 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ 12*n*A/ε)
      nlinarith [Real.sqrt_nonneg (12*n*A/ε)]
    rw [div_le_iff₀ hε] at h1
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  let s := min ε (ε/(12*n*R))
  have hs : 0 < s := by positivity
  have hRs : n * (R*s) ≤ ε/12 := by
    calc _ ≤ (n:ℝ) * (R * (ε/(12*n*R))) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hτ : 0 < s/n := by positivity
  rcases lt_or_ge (gap f n (s/n) a e) 0 with h1 | h1
  · refine ⟨∅, by simp, by simp, (h.bin_fit hn ha hae he).mono ?_⟩
    have h2 : bias f a e ≤ height f a e/n + s/n := by unfold gap at h1; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hn'.le
    rw [← add_div, mul_div_cancel₀ _ hn'.ne'] at h3
    have : s ≤ ε := min_le_left _ _
    simp only [rough, Finset.sum_empty, mul_zero]; linarith
  obtain ⟨S, L, hS, hL, hf⟩ := h.chain hn hτ he ha hae h1
  have key {S : Finset (ℝ × ℝ)} (hS : FullBins f n (s/n) a e S) :=
    h.full_sum hS ha he hn hR hs.le le_rfl
  have h2 := key hS
  have h3 := key hL
  have h4 : 0 ≤ height f a e := h.height_nonneg hae.le
  rw [mul_add] at h2 h3
  rw [Finset.sum_singleton] at h3
  have ht : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  rcases le_total (rough (sq f) S) (rough (sq f) {L}) with h5 | h5
  · refine ⟨{L}, hL.sub, hL.disj, hf.mono ?_⟩
    have := mul_le_mul_of_nonneg_left h5 ht
    linarith
  · refine ⟨S, hS.sub, hS.disj, hf.mono ?_⟩
    have := mul_le_mul_of_nonneg_left h5 ht
    linarith

/-- The best mesh partition of one block. -/
theorem mesh_fit (hn : 0 < n) (hm : 0 < m) (hJ : J < N) :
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

/-- The mean heights of the blocks. -/
theorem height_sum (hN : 0 < N) :
    ∑ J ∈ Finset.range N, height f ((J:ℝ)/N) (((J:ℝ)+1)/N) = N := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 := Finset.sum_range_sub (fun J : ℕ => prim f ((J:ℝ)/N)) N
  rw [Nat.cast_zero, zero_div, div_self hN'.ne', h.prim_one, prim_zero, sub_zero] at h1
  refine Eq.trans ?_ ((congrArg ((N:ℝ) * ·) h1).trans (mul_one _))
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have e : ((J:ℝ)+1)/N - (J:ℝ)/N = 1/N := by ring
  rw [height, e, Nat.cast_succ]; field_simp

/-- **The blocks together.** Those in U are cut by Lemma 2. -/
theorem mix_fits (hn : 0 < n) (hm : 0 < m) (hN : 0 < N) {U : Finset ℕ}
    (hU : U ⊆ Finset.range N) : ∃ S, Family S ∧
      (∀ I ∈ S, ∃ J ∈ U, (J:ℝ)/N ≤ I.1 ∧ I.2 ≤ ((J:ℝ)+1)/N) ∧
      Fits (iidLaw (densLaw f) n) f 0 1 (∑ J ∈ Finset.range N \ U, blockRisk f n N m J +
        12 * (n:ℝ)^(1/3:ℝ) * rough (sq f) S + 3 * N) := by
  classical
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hlt (J : ℕ) : (J:ℝ)/N < ((J:ℝ)+1)/N := by gcongr; linarith
  have hB {J : ℕ} (hJ : J ∈ U) : J < N := Finset.mem_range.mp (hU hJ)
  have key (J : ℕ) : ∃ S : Finset (ℝ × ℝ), J < N →
      (∀ I ∈ S, (J:ℝ)/N ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ ((J:ℝ)+1)/N) ∧
      (S : Set (ℝ × ℝ)).PairwiseDisjoint (fun I => Ioc I.1 I.2) ∧
      Fits (iidLaw (densLaw f) n) f ((J:ℝ)/N) (((J:ℝ)+1)/N) (12 * (n:ℝ)^(1/3:ℝ) *
        rough (sq f) S + 2 * height f ((J:ℝ)/N) (((J:ℝ)+1)/N) + 1) := by
    by_cases hJ : J < N
    · obtain ⟨S, hS⟩ := h.cut_block hn (by positivity) (hlt J) (block_end_le hJ) one_pos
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
    have h1 := fits_blocks (N := N) (Nat.zero_le N) (c := fun J => (if J ∈ U then
      12 * (n:ℝ)^(1/3:ℝ) * rough (sq f) (S J) else blockRisk f n N m J) + (2 * H J + 1))
      (P := iidLaw (densLaw f) n) (f := f) fun J _ hJ => by
        by_cases hb : J ∈ U
        · rw [ite_eq_left hb, ← add_assoc]; exact (hS J hJ).2.2
        · rw [ite_eq_right hb]
          exact (h.mesh_fit hn hm hJ).mono (by linarith [hH J])
    rw [Nat.cast_zero, zero_div, div_self hN'.ne', ← Finset.range_eq_Ico,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h.height_sum hN,
      Finset.sum_const, Finset.card_range, nsmul_one, ← Finset.sum_sdiff hU] at h1
    refine h1.mono (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun J hJ => ite_eq_right (Finset.mem_sdiff.mp hJ).2,
      Finset.sum_congr rfl fun J hJ => ite_eq_left hJ, ← Finset.mul_sum, rough,
      Finset.sum_biUnion hdis]
    simp only [rough]; ring

end LDens
end OracleCount.SquareRisk.Block
