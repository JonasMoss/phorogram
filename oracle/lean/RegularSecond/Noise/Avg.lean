module

public import RegularSecond.Noise.Menu

/-! # Averages of the noise near m₀ are negligible -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}

/-- One choice of the fine grid for all large n. -/
theorem exists_transfer (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ → ℕ, ∀ᶠ n : ℕ in atTop, 0 < M n ∧ n ≤ M n ∧ (∀ m ∈ menuF n, m ∣ M n) ∧
      ∀ E S : Set (ℕ → ℝ), MeasurableSet E → MeasurableSet S →
      (∀ z z' : ℕ → ℝ, (∀ m ∈ menuF n, |z m - z' m| ≤ log n ^ 5 / n) → z ∈ E → z' ∈ S) →
      sampleLaw f n {X | (fun m => form K a v f m X) ∈ E} ≤
        ENNReal.ofReal (C / n) + normalLaw (Fin (M n)) {w | gFam K a v f n (M n) w ∈ S} := by
  obtain ⟨C, hC, h⟩ := menu_transfer hf ha v
  exact ⟨C, hC, h.choice⟩

theorem ennreal_add_zero {u w : ℕ → ENNReal} {p : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, u n ≤ ENNReal.ofReal (C / n) + w n)
    (hw : ∀ᶠ n in atTop, w n ≤ ENNReal.ofReal (p n)) (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (C / n) + ENNReal.ofReal (p n)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C)).add
      (ENNReal.tendsto_ofReal hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [h, hw] with n a1 a2 using a1.trans (add_le_add_right a2 _)

/-- The average of the matrices and vectors over a set of numbers of bins. -/
theorem gVar_avg {κ : Type*} [Fintype κ] {I : Finset ℕ} (hI : I.Nonempty) (A : ℕ → Matrix κ κ ℝ)
    (b : ℕ → κ → ℝ) {V : ℝ} (h : ∀ m ∈ I, gVar (A m) (b m) ≤ V) :
    gVar ((I.card : ℝ)⁻¹ • ∑ k ∈ I, A k) ((I.card : ℝ)⁻¹ • ∑ k ∈ I, b k) ≤ V := by
  have hc : (0:ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr hI
  rw [Maxima.gVar_smul, gVar, gCov_sum_left]
  have h1 : ∀ k ∈ I, gCov (A k) (b k) (∑ k ∈ I, A k) (∑ k ∈ I, b k) ≤ I.card * V := by
    intro k hk
    rw [gCov_comm, gCov_sum_left]
    refine (Finset.sum_le_card_nsmul _ _ V fun j hj => ?_).trans_eq (nsmul_eq_mul _ _)
    linarith [(le_abs_self _).trans (gCov_abs_le (A j) (A k) (b j) (b k)), h j hj, h k hk]
  calc _ ≤ (I.card:ℝ)⁻¹ ^ 2 * (I.card * (I.card * V)) := by
        gcongr
        exact (Finset.sum_le_card_nsmul _ _ _ h1).trans_eq (nsmul_eq_mul _ _)
    _ = V := by field_simp

/-- **Averages near m₀ are small compared with γ_n.** -/
theorem avg_small (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) {I : ℕ → Finset ℕ}
    (hI : ∀ᶠ n in atTop, (I n).Nonempty ∧ ∀ m ∈ I n,
      |(m:ℝ) - bestCount f' n| ≤ bestCount f' n / 2) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ε * unitScale f f' n <
      |(∑ m ∈ I n, form K a v f m X) / (I n).card|}) atTop (𝓝 0) := by
  obtain ⟨C, hC, M, htr⟩ := exists_transfer hf ha v
  obtain ⟨C1, hC1, hvar⟩ := frame_var hf ha v
  obtain ⟨C2, hC2, hsize⟩ := near_size hf
  obtain ⟨q, hq, hop⟩ := frA_op hf ha
  have hl := l2_pos hf
  set R := C1 * C2 + (8 * q) ^ 2
  have hR : 0 < R := by positivity
  let s (n : ℕ) : ℝ := ε / 2 * l2 f / √R * √(log (bestCount f' n))
  have hs : Tendsto s atTop atTop :=
    ((tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (best_tendsto hf))).const_mul_atTop
      (by positivity))
  refine ennreal_add_zero (C := C) (p := fun n => 2 * exp (1 - s n))
    (w := fun n => normalLaw (Fin (M n)) {w | ε / 2 * unitScale f f' n <
      |(∑ m ∈ I n, gFam K a v f n (M n) w m) / (I n).card|}) ?_ ?_ ?_
  · filter_upwards [htr, hI, near_menu hf, log_le_scale hf 5 (half_pos hε)]
      with n ⟨hM, _, hd, h⟩ ⟨hne, hnear⟩ hmenu herr
    have hc : (0:ℝ) < (I n).card := by exact_mod_cast Finset.card_pos.mpr hne
    refine h {z | ε * unitScale f f' n < |(∑ m ∈ I n, z m) / (I n).card|}
      {z | ε / 2 * unitScale f f' n < |(∑ m ∈ I n, z m) / (I n).card|}
      (measurableSet_lt measurable_const (by fun_prop))
      (measurableSet_lt measurable_const (by fun_prop)) fun z z' hz hE => ?_
    have h1 : |(∑ m ∈ I n, z m) / (I n).card - (∑ m ∈ I n, z' m) / (I n).card| ≤
        log n ^ 5 / n := by
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hc, div_le_iff₀ hc, mul_comm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun m hm =>
        hz m (hmenu m (hnear m hm))).trans_eq (nsmul_eq_mul _ _))
    simp only [mem_ofPred_eq] at hE ⊢
    have h2 := abs_sub_abs_le_abs_sub ((∑ m ∈ I n, z m) / (I n).card)
      ((∑ m ∈ I n, z' m) / (I n).card)
    linarith
  · filter_upwards [htr, hI, near_menu hf, hsize, (best_tendsto hf).eventually_ge_atTop 1,
      eventually_ge_atTop 1] with n ⟨hM, _, hd, _⟩ ⟨hne, hnear⟩ hmenu hsz hb hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hc : (0:ℝ) < (I n).card := by exact_mod_cast Finset.card_pos.mpr hne
    set b := bestCount f' n
    have hm0 {m} (hm : m ∈ I n) : 0 < m := (mem_menuF.mp (hmenu m (hnear m hm))).1.1
    have e (w : Fin (M n) → ℝ) : (∑ m ∈ I n, gFam K a v f n (M n) w m) / (I n).card =
        gForm (((I n).card : ℝ)⁻¹ • ∑ k ∈ I n, frA K a f n (M n) k)
          (((I n).card : ℝ)⁻¹ • ∑ k ∈ I n, frB v f n (M n) k) w := by
      rw [Maxima.gForm_smul, gForm_sum, div_eq_inv_mul]
      congr 1
      exact Finset.sum_congr rfl fun m hm => by simp only [gFam, hmenu m (hnear m hm), ite_true]
    have hV : 0 < R * (b / n ^ 2) := by positivity
    have hb2 : 1 / (n:ℝ) ^ 2 ≤ b / n ^ 2 := by gcongr
    have hT := gauss_tail (A := ((I n).card : ℝ)⁻¹ • ∑ k ∈ I n, frA K a f n (M n) k) (q := q / n)
      (V := R * (b / n ^ 2)) (by
        rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum,
          Finset.sum_congr rfl fun k _ => frA_symm K a f n (M n) k])
      (by
        have := Maxima.opBound_smul (opBound_sum fun k hk =>
          (hop hn (hm0 hk) hM (hd k (hmenu k (hnear k hk)))).2) ((I n).card : ℝ)⁻¹
        rwa [abs_of_pos (inv_pos.mpr hc), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this)
      (((I n).card : ℝ)⁻¹ • ∑ k ∈ I n, frB v f n (M n) k) hV (by
        refine le_sqrt_of_sq_le ?_
        calc _ = (8 * q) ^ 2 * (1 / n ^ 2) := by ring
          _ ≤ R * (b / n ^ 2) := by
              have : (8 * q) ^ 2 ≤ R := by simp only [R]; linarith [mul_pos hC1 hC2]
              gcongr)
      (by
        refine gVar_avg hne _ _ fun m hm => ?_
        refine (hvar hn (hm0 hm) hM (hd m (hmenu m (hnear m hm)))).trans ?_
        calc _ ≤ C1 * (C2 * (b / n ^ 2)) := by gcongr; exact hsz m (hnear m hm)
          _ = C1 * C2 * (b / n ^ 2) := by ring
          _ ≤ _ := by
              have : C1 * C2 ≤ R := by simp only [R]; linarith [sq_nonneg (8 * q)]
              gcongr) (s n)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun w hw => ?_).trans hT)
    rw [mem_ofPred_eq, e] at hw
    refine le_trans (le_of_eq ?_) hw.le
    rw [unitScale_eq hf, sqrt_mul hR.le]
    have : √R ≠ 0 := by positivity
    simp only [s]; field_simp; rfl
  · have h1 : Tendsto (fun n => 1 - s n) atTop atBot :=
      ((tendsto_const_nhds (x := (1:ℝ))).add_atBot (tendsto_neg_atTop_atBot.comp hs)).congr
        fun n => (sub_eq_add_neg _ _).symm
    have h2 := (tendsto_exp_atBot.comp h1).const_mul 2
    rw [mul_zero] at h2
    exact h2

/-- The window is not empty and lies near m₀. -/
theorem window_near (hf : UnitDensity f f') {η : ℝ} (hη : η < 1/4) (h0 : -(3/4) < η) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, (window f' η n).Nonempty ∧ (∀ m ∈ window f' η n,
      |(m:ℝ) - bestCount f' n| ≤ bestCount f' n ^ (3/4 + η)) ∧
      T * bestCount f' n ^ (3/4 + η) ≤ bestCount f' n ∧ ⌈bestCount f' n⌉₊ ∈ window f' η n := by
  have h1 := (tendsto_rpow_atTop (show 0 < 1/4 - η by linarith)).comp (best_tendsto hf)
  filter_upwards [(best_tendsto hf).eventually_ge_atTop 1, h1.eventually_ge_atTop T] with n hb hT
  simp only [Function.comp] at hT
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have hw1 : 1 ≤ b ^ (3/4 + η) := one_le_rpow hb (by linarith)
  have hc : ⌈b⌉₊ ∈ window f' η n := by
    rw [window, Finset.mem_Icc]
    refine ⟨Nat.ceil_le_ceil (by linarith), Nat.le_floor ?_⟩
    linarith [Nat.ceil_lt_add_one hb0.le]
  refine ⟨⟨_, hc⟩, fun m hm => ?_, ?_, hc⟩
  · obtain ⟨h2, h3⟩ := Finset.mem_Icc.mp hm
    have h4 := Nat.ceil_le.mp h2
    have h5 := (Nat.le_floor_iff (by linarith)).mp h3
    rw [abs_le]; constructor <;> linarith
  · calc _ ≤ b ^ (1/4 - η) * b ^ (3/4 + η) := by gcongr
      _ = b := by rw [← rpow_add hb0]; norm_num

theorem window_half (hf : UnitDensity f f') {η : ℝ} (hη : η < 1/4) (h0 : -(3/4) < η) :
    ∀ᶠ n : ℕ in atTop, (window f' η n).Nonempty ∧ ∀ m ∈ window f' η n,
      |(m:ℝ) - bestCount f' n| ≤ bestCount f' n / 2 := by
  filter_upwards [window_near hf hη h0 2] with n ⟨h1, h2, h3, _⟩
  exact ⟨h1, fun m hm => (h2 m hm).trans (by linarith)⟩

theorem meanSmall (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) :
    MeanSmall f f' K a v := fun ε hε => ⟨1/4, by norm_num, fun η hη =>
  avg_small hf ha v (window_half hf hη.2 (by linarith [hη.1])) hε⟩

theorem pointSmall (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) :
    PointSmall f f' K a v := fun ε hε => by
  have h := avg_small (I := fun n => {⌈bestCount f' n⌉₊}) hf ha v (by
    filter_upwards [(best_tendsto hf).eventually_ge_atTop 2] with n hb
    refine ⟨Finset.singleton_nonempty _, fun m hm => ?_⟩
    rw [Finset.mem_singleton.mp hm]
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ bestCount f' n by linarith)
    have h2 := Nat.le_ceil (bestCount f' n)
    rw [abs_le]; constructor <;> linarith) hε
  simpa using h

end OracleCount.RegularSecond.Noise
