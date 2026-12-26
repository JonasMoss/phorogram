module

public import RegularSecond.Noise.Best

/-! # Noise on the menu, and at rate m₀^{1/2+η}/n near m₀

The Gaussian moment generating function and a union bound suffice, since the coupling error is a
power of log n over n on the whole menu. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}

/-- **All forms on the menu at once.** -/
theorem menu_union (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, sampleLaw f n
      {X | ∃ m ∈ menuF n, C * log n ^ 5 * (√m / n) < |form K a v f m X|} ≤ ENNReal.ofReal (C / n) := by
  obtain ⟨C1, hC1, htr⟩ := menu_transfer hf ha v
  obtain ⟨C2, hC2, htail⟩ := frame_tail hf ha v
  refine ⟨C1 + 2 * exp 1 + 4 * C2 + 1, by positivity, ?_⟩
  filter_upwards [htr, menu_facts, eventually_ge_atTop 1] with n ⟨M, hM, _, hd, h⟩ ⟨hL2, _⟩ hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  set L := log (n:ℝ)
  have hL1 : 1 ≤ L := by linarith
  set C := C1 + 2 * exp 1 + 4 * C2 + 1
  have hCe : 0 < exp 1 := exp_pos 1
  let E : Set (ℕ → ℝ) := ⋃ m ∈ menuF n, {z | C * L ^ 5 * (√m / n) < |z m|}
  let S : Set (ℕ → ℝ) := ⋃ m ∈ menuF n, {z | (C - 1) * L ^ 5 * (√m / n) < |z m|}
  have hm (c : ℝ) (m : ℕ) : MeasurableSet {z : ℕ → ℝ | c < |z m|} :=
    measurableSet_lt measurable_const (measurable_pi_apply m).abs
  have h1 := h E S (Finset.measurableSet_biUnion _ fun m _ => hm _ m)
    (Finset.measurableSet_biUnion _ fun m _ => hm _ m) (by
      intro z z' hz hE
      obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.mp hE
      refine mem_iUnion₂.mpr ⟨m, hm, ?_⟩
      have a1 := hz m hm
      have a2 : (1:ℝ) ≤ √m := one_le_sqrt.mpr (by exact_mod_cast (mem_menuF.mp hm).1.1)
      have a3 : L ^ 5 / n ≤ L ^ 5 * (√m / n) := by
        rw [← mul_div_assoc]; gcongr; exact le_mul_of_one_le_right (by positivity) a2
      have a4 : |z m| ≤ |z' m| + |z m - z' m| := by
        have := abs_add_le (z' m) (z m - z' m); rwa [add_sub_cancel] at this
      simp only [mem_ofPred_eq] at hzm ⊢
      nlinarith)
  have e : {X : Fin n → ℝ | ∃ m ∈ menuF n, C * L ^ 5 * (√m / n) < |form K a v f m X|} =
      {X | (fun m => form K a v f m X) ∈ E} := by
    ext X; simp only [E, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [e]
  refine h1.trans ?_
  have h2 : normalLaw (Fin M) {w | gFam K a v f n M w ∈ S} ≤ ENNReal.ofReal (2 * exp 1 / n) := by
    have e2 : {w : Fin M → ℝ | gFam K a v f n M w ∈ S} =
        ⋃ m ∈ menuF n, {w | (C - 1) * L ^ 5 * (√m / n) < |gFam K a v f n M w m|} := by
      ext w; simp only [S, mem_ofPred_eq, mem_iUnion, exists_prop]
    have h3 : ∀ m ∈ menuF n, normalLaw (Fin M)
        {w | (C - 1) * L ^ 5 * (√m / n) < |gFam K a v f n M w m|} ≤
        ENNReal.ofReal (2 * exp 1 / (n:ℝ) ^ 2) := by
      intro m hm
      obtain ⟨⟨hm0, -⟩, hm1⟩ := mem_menuF.mp hm
      have h4 := htail (n := n) (by omega) hm0 hM (hd m hm) (2 * L)
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun w hw => ?_).trans (h4.trans_eq ?_))
      · simp only [gFam, hm, ite_true, mem_ofPred_eq] at hw ⊢
        refine le_trans ?_ hw.le
        calc _ ≤ 2 * L * (C2 * (2 * L ^ 2 * (√m / n))) := by
              gcongr; exact (menu_size hn hL1 hm1).1
          _ = 4 * C2 * L ^ 3 * (√m / n) := by ring
          _ ≤ (C - 1) * L ^ 5 * (√m / n) := by
              have c1 : 4 * C2 ≤ C - 1 := by simp only [C]; linarith
              have c2 : L ^ 3 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
              have c0 : 0 ≤ C - 1 := by linarith
              gcongr
      · rw [exp_sub, show 2 * L = log ((n:ℝ) ^ 2) by rw [log_pow]; norm_num [L],
          exp_log (by positivity)]; ring
    rw [e2]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h3).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : ((menuF n).card : ℝ) ≤ n := by exact_mod_cast card_menuF n
    calc _ ≤ n * (2 * exp 1 / (n:ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  refine (add_le_add_right h2 _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr
  simp only [C]; linarith

theorem tendsto_zero_of_le {u : ℕ → ENNReal} {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, u n ≤ ENNReal.ofReal (C / n)) : Tendsto u atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (C / n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ => bot_le) h

theorem menuSmall (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) : MenuSmall f K a v := by
  obtain ⟨C, hC, h⟩ := menu_union hf ha v
  intro κ hκ
  refine tendsto_zero_of_le (C := C) ?_
  filter_upwards [h, menu_facts, log_pow_le 11 ((C / κ) ^ 2) (p := 1/3) (by norm_num),
    eventually_ge_atTop 1] with n h1 ⟨hL2, hme⟩ h3 hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (measure_mono ?_).trans h1
  rintro X ⟨m, hm, hX⟩
  refine ⟨m, mem_menuF.mpr ⟨hme m hm, hm⟩, lt_of_le_of_lt ?_ hX⟩
  have hL : 0 < log (n:ℝ) := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast (hme m hm).1
  have h4 := hm.1
  rw [div_le_iff₀ hL] at h4
  have h5 : C / κ * log n ^ 5 ≤ √m := by
    refine le_sqrt_of_sq_le (le_of_mul_le_mul_right ?_ hL)
    calc _ = (C / κ) ^ 2 * log n ^ 11 := by ring
      _ ≤ _ := h3.trans h4
  calc _ = κ * (C / κ * log n ^ 5) * √m / n := by field_simp
    _ ≤ κ * √m * √m / n := by gcongr
    _ = κ * (m / n) := by rw [mul_assoc, mul_self_sqrt hm0.le]; ring
    _ ≤ _ := by gcongr; linarith [(by positivity : (0:ℝ) ≤ 1 / m ^ 2)]

theorem nearSmall (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) :
    NearSmall f f' K a v := by
  obtain ⟨C, hC, h⟩ := menu_union hf ha v
  intro η hη
  refine tendsto_zero_of_le (C := C) ?_
  filter_upwards [h, near_menu hf, log_le_best hf 5 (2 * C) hη,
    (best_tendsto hf).eventually_gt_atTop 0, eventually_ge_atTop 1] with n h1 h2 h3 hb hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (measure_mono ?_).trans h1
  rintro X ⟨m, hm, hX⟩
  refine ⟨m, h2 m hm, lt_of_le_of_lt ?_ hX⟩
  have h4 : √(m:ℝ) ≤ 2 * √(bestCount f' n) := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)],
      ← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt (by linarith [(abs_le.mp hm).2])
  have hL := log_natCast_nonneg n
  calc _ ≤ C * log n ^ 5 * (2 * √(bestCount f' n) / n) := by gcongr
    _ = √(bestCount f' n) * (2 * C * log n ^ 5) / n := by ring
    _ ≤ √(bestCount f' n) * bestCount f' n ^ η / n := by gcongr
    _ = _ := by rw [rpow_add hb, sqrt_eq_rpow]

end OracleCount.RegularSecond.Noise
