module

public import RoughRisk.Pilot.Share

/-! # Small trees for rough densities (Lemma 2)

With the error r^(-3) per piece, the best tree has o(r) pieces. Let K be the first level with
2^K > r V. Level K+t has at most r a(t) bad intervals by condition (D), and level K-1-t at most
2^(K-1-t) of them. Both bounds have a finite sum over t, and for each t the count is o(r) by
`level_zero`. So dominated convergence gives the claim. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk
variable {f : ℝ → ℝ} {M : ℝ}

/-- All levels together. -/
theorem levels_zero (h : BDens f M) (hg : Graded f) (hs : ∀ᵐ x ∂unitVol, ∃ d, SlopeAt f x d)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ d, ∑ l ∈ Finset.range d, (cnt f (1 / r m ^ 3) l 0 1 : ℝ) ≤ ε * r m := by
  obtain ⟨A, hA, hS⟩ := hg
  obtain ⟨V, hV, hV1⟩ : ∃ V, A 0 ≤ V ∧ 1 ≤ V := ⟨max (A 0) 1, le_max_left _ _, le_max_right _ _⟩
  have hV0 : 0 < V := one_pos.trans_le hV1
  have hK : ∀ m, ∃ K : ℕ, 1 ≤ r m → r m * V < 2 ^ (K+1) ∧ 2 ^ K ≤ r m * V := fun m => by
    by_cases h1 : 1 ≤ r m
    · obtain ⟨K, k1, k2⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le h1 hV1) one_lt_two
      exact ⟨K, fun _ => ⟨k2, k1⟩⟩
    · exact ⟨0, fun h => absurd h h1⟩
  choose K hK using hK
  have hr1 := hr.eventually_ge_atTop 1
  have hr0 : ∀ᶠ m in atTop, 0 < r m := hr.eventually_gt_atTop 0
  have hKt : Tendsto K atTop atTop := tendsto_atTop.mpr fun b => by
    filter_upwards [hr1, hr.eventually_ge_atTop (2 ^ b)] with m h1 h2
    have h3 : (2:ℝ) ^ b < 2 ^ (K m + 1) :=
      (h2.trans (le_mul_of_one_le_right (by linarith) hV1)).trans_lt (hK m h1).1
    have := (pow_lt_pow_iff_right₀ one_lt_two).mp h3
    omega
  let N : ℕ → ℕ → ℝ := fun m l => (cnt f (1 / r m ^ 3) l 0 1 : ℝ) / r m
  have s1 : Tendsto (fun m => ∑' t, N m (K m + 1 + t)) atTop (𝓝 (∑' _ : ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hA (fun t => ?_) ?_
    · refine level_zero h hs (k := V) (K := 2 * V * 2 ^ t) hV0 hr0
        (tendsto_atTop_mono (fun m => by omega) hKt) ?_ ?_
      · filter_upwards [hr1] with m hm
        rw [pow_add _ (K m + 1)]
        nlinarith [(hK m hm).1, one_le_pow₀ (one_le_two (α := ℝ)) (n := t),
          pow_pos (two_pos (α := ℝ)) (K m + 1)]
      · filter_upwards [hr1] with m hm
        rw [pow_add _ (K m + 1), pow_succ]
        calc _ ≤ r m * V * 2 * 2 ^ t := by gcongr; exact (hK m hm).2
          _ = _ := by ring
    · filter_upwards [hr1] with m hm t
      have h0 : 0 < r m := one_pos.trans_le hm
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ h0, mul_comm]
      refine cnt_rough hS hV h0 ?_
      rw [pow_add _ (K m + 1)]
      exact mul_le_mul_of_nonneg_right (hK m hm).1.le (by positivity)
  have s2 : Tendsto (fun m => ∑' t, if t ≤ K m then N m (K m - t) else 0) atTop
      (𝓝 (∑' _ : ℕ, 0)) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_geometric_two.mul_left V) (fun t => ?_) ?_
    · have h1 : Tendsto (fun m => N m (K m - t)) atTop (𝓝 0) := by
        have e : ∀ᶠ m in atTop, (2:ℝ) ^ (K m - t) * 2 ^ t = 2 ^ K m :=
          (hKt.eventually_ge_atTop t).mono fun m hm => by rw [← pow_add, Nat.sub_add_cancel hm]
        refine level_zero h hs (k := V / 2 / 2 ^ t) (K := V) (by positivity) hr0
          (tendsto_sub_atTop_nat t |>.comp hKt) ?_ ?_
        · filter_upwards [hr1, e] with m hm e
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), e]
          have := (hK m hm).1
          rw [pow_succ] at this
          linarith
        · filter_upwards [hr1, e] with m hm e
          have := (hK m hm).2
          rw [← e] at this
          nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := t),
            pow_pos (two_pos (α := ℝ)) (K m - t)]
      exact h1.congr' ((hKt.eventually_ge_atTop t).mono fun m hm => (ite_eq_left hm).symm)
    · filter_upwards [hr1] with m hm t
      have h0 : 0 < r m := one_pos.trans_le hm
      split_ifs with ht
      · rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ h0, one_div_pow]
        have e : (2:ℝ) ^ (K m - t) * 2 ^ t = 2 ^ K m := by rw [← pow_add, Nat.sub_add_cancel ht]
        have h2 : (cnt f (1 / r m ^ 3) (K m - t) 0 1 : ℝ) ≤ 2 ^ (K m - t) := by
          exact_mod_cast cnt_le _ _ _
        refine h2.trans ?_
        rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), e, mul_comm V]
        exact (hK m hm).2
      · simp; positivity
  rw [tsum_zero] at s1 s2
  have s3 := s1.add s2
  rw [add_zero] at s3
  filter_upwards [hr1, s3.eventually (ge_mem_nhds hε)] with m hm h1 d
  have h0 : 0 < r m := one_pos.trans_le hm
  have hN : ∀ l, 0 ≤ N m l := fun l => by positivity
  rw [← div_le_iff₀ h0, Finset.sum_div]
  refine le_trans ?_ h1
  have b1 : Summable fun t => N m (K m + 1 + t) := by
    refine .of_nonneg_of_le (fun t => hN _) (fun t => ?_) hA
    rw [div_le_iff₀ h0, mul_comm]
    refine cnt_rough hS hV h0 ?_
    rw [pow_add _ (K m + 1)]
    exact mul_le_mul_of_nonneg_right (hK m hm).1.le (by positivity)
  calc ∑ l ∈ Finset.range d, N m l ≤ ∑ l ∈ Finset.range (K m + 1 + d), N m l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => hN _
    _ = ∑ t ∈ Finset.range d, N m (K m + 1 + t) + ∑ l ∈ Finset.range (K m + 1), N m l := by
        rw [Finset.sum_range_add, add_comm]
    _ ≤ _ := add_le_add (b1.sum_le_tsum _ fun _ _ => hN _) ?_
  rw [← Finset.sum_range_reflect, tsum_eq_sum (s := Finset.range (K m + 1)) fun t ht => ite_eq_right (by
    simpa using ht)]
  refine (Finset.sum_congr rfl fun t ht => ?_).le
  rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using ht)]
  congr 1

/-- **Lemma 2.** For large m = r^3 some tree with at most ε r pieces has error r^(-3) on each. -/
theorem small_trees (h : BDens f M) (hg : Graded f) (hs : ∀ᵐ x ∂unitVol, ∃ d, SlopeAt f x d)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∃ T : Tree, (T.leaves : ℝ) ≤ ε * r m ∧
      JumpRisk.Good f T 0 1 (1 / r m ^ 3 * T.leaves) := by
  filter_upwards [levels_zero h hg hs hr (half_pos hε), hr.eventually_ge_atTop (2 / ε),
    hr.eventually_gt_atTop 0] with m h1 h2 h0
  have he : 0 < 1 / r m ^ 3 := by positivity
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (M ^ 2 / (1 / r m ^ 3)) one_lt_two
  obtain ⟨T, t1, t2⟩ := tree_cnt (f := f) (e := 1 / r m ^ 3) d 0 1 fun b => by
    refine ⟨0, 0, ?_⟩
    have hw : (0:ℝ) < 1 / 2 ^ d := by positivity
    have h3 := intervalIntegral.integral_mono_on (a := b) (b := b + 1 / 2 ^ d) (by linarith)
      (line_int h (u := fun x => 0 + 0 * (x - (b + 1 / 2 ^ d / 2))) (by fun_prop) _ _)
      (intervalIntegrable_const (c := M ^ 2)) fun x _ => by
        rw [zero_mul, add_zero, zero_sub, neg_sq]
        exact pow_le_pow_left₀ (h.nonneg x) (h.le x) 2
    refine h3.trans ?_
    rw [div_lt_iff₀ he] at hd
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, one_div_mul_eq_div,
      div_le_iff₀ (by positivity)]
    linarith
  refine ⟨T, ?_, t2⟩
  have h3 : (T.leaves : ℝ) ≤ 1 + ∑ l ∈ Finset.range d, (cnt f (1 / r m ^ 3) l 0 1 : ℝ) := by
    exact_mod_cast t1
  rw [div_le_iff₀ hε] at h2
  linarith [h1 d]

end OracleCount.RoughRisk
