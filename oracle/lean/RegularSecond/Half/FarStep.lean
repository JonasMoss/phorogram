module

public import RegularSecond.Half.Far
public import RegularSecond.Half.ShellStep

/-! # Beyond the last shell, and the core -/

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ}

theorem exists_total (f f' : ℝ → ℝ) : ∃ B : ℝ, 1 ≤ B ∧
    ∑' i, total f f' i ≤ B ∧ 2 * ∫ x, posLog |x| ^ (1/6 : ℝ) * f x ≤ B :=
  ⟨max 1 (max (∑' i, total f f' i) (2 * ∫ x, posLog |x| ^ (1/6 : ℝ) * f x)), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

/-- **The far bins**, on either side. The bound V has mean of order (log n)/s. -/
theorem far_step (hf : DensityHalf f f') (hlog : LogMoment f (1/6)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n k : ℕ} {H : ℝ}, 81 ≤ n → 1 / (n:ℝ) ≤ H → 16 ≤ n * H ^ 2 →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤ K * 2 ^ k / n ^ 4 ∧
    ∃ V : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ V X) ∧ Integrable V (sampleLaw f n) ∧
      ∫ X, V X ∂sampleLaw f n ≤ K / 2 ^ k ∧
      ∀ X ∉ E, ∀ h a, H ≤ h → h ≤ 1 → 0 ≤ a → a ≤ 1 → ∀ u v : ℤ,
        (∀ j ∈ Finset.Ico u v, ((n ^ 2 ^ k : ℕ) : ℤ) ≤ |j|) →
        gainOn f h a X (Finset.Ico u v) ≤
          K * √(log n) / (n * √h) + K * (log n * (2 ^ k * log n) ^ (1/6 : ℝ)) / n +
          K * 2 ^ k / (n ^ 3 * h) + V X := by
  obtain ⟨K, hK, H₁⟩ := far_bound hf
  obtain ⟨B, hB, hB1, hB2⟩ := exists_total f f'
  refine ⟨2 * K + 512 * B + 4 * B ^ 2 + 4, by positivity, ?_⟩
  intro n k H hn hnH hnH2
  have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0:ℝ) < n := by linarith
  have hL : 0 < log n := log_pos hn1
  have hL1 : 1 ≤ log n := by
    rw [← log_exp 1]
    refine log_le_log (exp_pos _) (exp_one_lt_d9.le.trans ?_)
    have : (81:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hnH
  have hB0 : 0 < B := by linarith
  have hnb : n ≤ n ^ 2 ^ k := Nat.le_self_pow (by positivity) n
  have hlb : log ((n ^ 2 ^ k : ℕ) : ℝ) = 2 ^ k * log n := by push_cast; rw [log_pow]; push_cast; rfl
  set s := 2 ^ k * log n
  have hs : 0 < s := by positivity
  have hsr : s / log n = 2 ^ k := by simp only [s]; field_simp
  generalize n ^ 2 ^ k = b at hnb hlb ⊢
  have hb1 : (81:ℝ) ≤ b := by exact_mod_cast hn.trans hnb
  let 𝓕 : Set ℤ := {i | (b:ℤ) ≤ i ^ 2}
  have h𝓕 (i : ℤ) (hi : i ∈ 𝓕) : (b:ℝ) ≤ (i:ℝ) ^ 2 := by exact_mod_cast hi
  have hsum (I : Finset ℤ) : ∑ i ∈ I, total f f' i ≤ B :=
    ((summable_total hf hlog).sum_le_tsum _ fun i _ => total_nonneg hf.toDensity i).trans hB1
  obtain ⟨E, e1, e2⟩ := H₁ (n := n) (𝓕 := 𝓕) (H := H) (s := 8 * log n) (r := s / log n)
    (Q := B * s ^ (-(1/6) : ℝ)) (A := B) (by omega) hnH (by positivity) (by positivity)
    (by positivity) hB0 (fun I hI => ⟨by
      refine le_trans (Finset.sum_le_sum fun i hi =>
        pMass_far hf.toDensity hlog hb1 (h𝓕 i (hI i hi))) ?_
      rw [hlb, ← Finset.sum_mul]
      have := hsum I
      gcongr, le_trans (Finset.sum_le_sum fun i _ => by
        have := pLog_nonneg hf.toDensity i
        have := pMass_nonneg hf.toDensity i
        unfold total; linarith) (hsum I)⟩)
  set Z := smallZone f f' (B * s ^ (-(1/6) : ℝ) / (s / log n)) (B / (s / log n)) 𝓕
  have hZm : MeasurableSet Z := measurableSet_smallZone _ _ _ _ _
  have l0 := lev_nonneg (log n) B s
  have hBL : 1 ≤ B * log n := one_le_mul_of_one_le_of_one_le hB hL1
  obtain ⟨i1, i2⟩ := integral_hits hf.toDensity hZm n
  have hZ : ∫ x in Z, f x ≤ B * s ^ (-(1/6) : ℝ) := by
    refine (mass_far hf.toDensity hlog hZm (b := b) (by linarith) fun x hx => ?_).trans ?_
    · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
      exact far_of_mem hb1 (h𝓕 i hi.1) (pieceWindow_subset i hx)
    · rw [hlb]
      have h7 := setIntegral_le_integral (s := Z) hlog
        (.of_forall (logWeight_nonneg hf.toDensity))
      have h8 : 2 * ∫ x in Z, posLog |x| ^ (1/6 : ℝ) * f x ≤ B := by linarith
      gcongr
  refine ⟨E, e1.trans ?_, fun X => 2 * lev (log n) B s / n * hits Z X, fun X =>
    mul_nonneg (by positivity) (hits_nonneg Z X), i1.const_mul _, ?_, ?_⟩
  · have x2 : exp (-2 * (8 * log n)) = 1 / (n:ℝ) ^ 16 := by
      conv_rhs => rw [← exp_log hn0]
      rw [← exp_natCast_mul, one_div, ← exp_neg]
      congr 1; push_cast; ring
    rw [x2, hsr]
    have y3 : 2 * (2:ℝ) ^ k * (K * n ^ 12 * (1 / (n:ℝ) ^ 16)) = 2 * K * 2 ^ k / n ^ 4 := by
      field_simp
    rw [y3]
    gcongr
    nlinarith [sq_nonneg B]
  · rw [integral_const_mul, i2]
    have m1 := lev_main hL hs hB0 hBL
    calc _ = 2 * (lev (log n) B s * ∫ x in Z, f x) := by field_simp
      _ ≤ 2 * (lev (log n) B s * (B * s ^ (-(1/6) : ℝ))) := by gcongr
      _ = 2 * (s * (lev (log n) B s * (B * s ^ (-(1/6) : ℝ)))) / s := by field_simp
      _ ≤ 2 * (2 * (B ^ 2 * log n)) / s := by gcongr
      _ = 4 * B ^ 2 / 2 ^ k := by simp only [s]; field_simp; ring
      _ ≤ _ := by gcongr; linarith
  · intro X hX h a h1 h2 h3 h4 u v huv
    have hh : 0 < h := hH.trans_le h1
    have hown : ∀ j ∈ Finset.Ico u v, ⌊a + j * h⌋ ∈ 𝓕 := fun j hj => by
      have hj1 := huv j hj
      have habs := Int.abs_eq_natAbs j
      have hbj : b ≤ j.natAbs := by omega
      have := owner_mem (b := j.natAbs) (j := j) (by omega : 1 ≤ n) (hnb.trans hbj) hH hnH2 h1 h2 h3
        (by linarith) habs.ge (by
          have : (1:ℤ) ≤ |j| := by omega
          rw [← habs]; nlinarith)
      have h5 := (mem_shellPieces.mp this).2
      exact le_trans (by exact_mod_cast hbj) h5
    refine (e2 X hX h a h1 h2 u v hown).trans ?_
    change 16 * √(2 * (8 * log n * (s / log n) * (lev (log n) B s * (B * s ^ (-(1/6) : ℝ))))) /
      (n * √h) + 32 * (8 * log n * (s / log n) * lev (log n) B s) / n +
      4 * (s / log n) / (n ^ 3 * h) + 2 * lev (log n) B s / n * hits Z X ≤ _
    have l1 := sqrt_lev (c := 4) (by norm_num) hL hs hB0 hBL
    have l2 := lev_top hL hs hB0 hBL
    have e8 : 8 * log n * (s / log n) = 8 * s := by field_simp
    have r2 : √(2 * (8 * log n * (s / log n) * (lev (log n) B s * (B * s ^ (-(1/6) : ℝ))))) ≤
        2 * 4 * (B * √(log n)) := by
      refine (sqrt_le_sqrt ?_).trans l1
      rw [e8]
      gcongr; norm_num
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ (2 * K + 384 * B + 4 * B ^ 2 + 4) * √(log n) := by positivity
      nlinarith
    · refine div_le_div_of_nonneg_right ?_ hn0.le
      rw [e8]
      have : 0 ≤ (2 * K + 4 * B ^ 2 + 4) * (log n * s ^ (1/6 : ℝ)) := by positivity
      nlinarith
    · rw [hsr]
      gcongr
      nlinarith [sq_nonneg B]

/-- The bins with index below n in absolute value. -/
theorem core_step (hf : DensityHalf f f') : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} {H : ℝ}, 81 ≤ n → 1 / (n:ℝ) ≤ H →
    ∃ E : Set (Fin n → ℝ), (sampleLaw f n).real E ≤ K / n ^ 4 ∧
      ∀ X ∉ E, ∀ h a, H ≤ h → h ≤ 1 → 0 ≤ a → a ≤ 1 →
        gainOn f h a X (Finset.Ico (-(n:ℤ)) n) ≤
          K * √(log n) / (n * √h) + K * log n / n + 2 / (n ^ 3 * h) := by
  obtain ⟨F, hF1, hF⟩ := exists_sup hf
  obtain ⟨K, hK, H₁⟩ := joint_bound hf.toDensity hF1 hF
  have hsm := summable_wide (ν := volume) (pr := id) measurable_id hf.integrable hf.nonneg
  set B := ∑' i, pMass f i
  have hB : 0 ≤ B := tsum_nonneg fun i => pMass_nonneg hf.toDensity i
  refine ⟨16 * K + 4 * √(20 * (F * (B + 1))) + 80 * F, by positivity, ?_⟩
  intro n H hn hnH
  have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0:ℝ) < n := by linarith
  have hL : 0 < log n := log_pos hn1
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hnH
  have hbj (j : ℤ) (hj : j ∈ Finset.Ico (-(n:ℤ)) n) : |(j:ℝ)| ≤ n := by
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.mp hj
    have : |j| ≤ (n:ℤ) := abs_le.mpr ⟨a1, a2.le⟩
    exact_mod_cast this
  obtain ⟨E, e1, e2⟩ := H₁ (n := n) (u := -(n:ℤ)) (v := n) (R := Finset.Icc (-((n:ℤ) + 5)) (n + 5))
    (M := n + 1) (H := H) (s := 10 * log n) (φ := F) (Q := B + 1) (by omega) hnH (by linarith)
    (by positivity) (by linarith) (by linarith)
    (fun j hj => ⟨by linarith [hbj j hj], (abs_add_le _ _).trans (by
      rw [abs_one]; linarith [hbj j hj])⟩) (fun _ _ x _ => hF x)
    ((Finset.sum_le_sum fun i _ => pieceWindow_mass_le hf.toDensity i).trans
      ((hsm.sum_le_tsum _ fun i _ => pMass_nonneg hf.toDensity i).trans (by
        change B ≤ B + 1; linarith)))
  refine ⟨E, e1.trans ?_, ?_⟩
  · have x2 : exp (-2 * (10 * log n)) = 1 / (n:ℝ) ^ 20 := by
      conv_rhs => rw [← exp_log hn0]
      rw [← exp_natCast_mul, one_div, ← exp_neg]
      congr 1; push_cast; ring
    rw [x2]
    calc _ ≤ K * n ^ 7 * (2 * n) ^ 4 * (1 / (n:ℝ) ^ 20) := by gcongr; linarith
      _ = 16 * K / n ^ 9 := by field_simp; norm_num
      _ ≤ _ := by
        gcongr
        · have := sqrt_nonneg (20 * (F * (B + 1)))
          nlinarith
        · exact hn1.le
        · norm_num
  · intro X hX h a h1 h2 h3 h4
    have hh : 0 < h := hH.trans_le h1
    obtain ⟨h₀, a₀, g1, g2, g3, g4, -, g6⟩ := e2 X hX h a h1 h2 h3 h4
    have hh₀ : 0 < h₀ := hH.trans_le g1
    rw [Finset.filter_true_of_mem fun j hj => by
      have k1 := abs_le.mp (hbj j hj)
      have k2 := Int.floor_le (a₀ + j * h₀)
      have k3 := Int.lt_floor_add_one (a₀ + j * h₀)
      have k4 : |(j:ℝ) * h₀| ≤ n := by
        rw [abs_mul, abs_of_pos hh₀]
        exact (mul_le_of_le_one_right (abs_nonneg _) g2).trans (hbj j hj)
      have k5 := abs_le.mp k4
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have : -((n:ℝ) + 5) ≤ ⌊a₀ + j * h₀⌋ := by linarith
        exact_mod_cast this
      · have : (⌊a₀ + j * h₀⌋ : ℝ) ≤ n + 5 := by linarith
        exact_mod_cast this] at g6
    have c3 := div_le_div_of_nonneg_right g6 (show 0 ≤ (n:ℝ) ^ 2 * h by positivity)
    rw [add_div, gainBound_div hn0 hh] at c3
    refine c3.trans (add_le_add (add_le_add ?_ ?_) (le_of_eq (by field_simp)))
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [show 2 * (10 * log n * (F * (B + 1))) = 20 * (F * (B + 1)) * log n by ring,
        sqrt_mul (by positivity)]
      have : 0 ≤ (16 * K + 80 * F) * √(log n) := by positivity
      nlinarith
    · refine div_le_div_of_nonneg_right ?_ hn0.le
      have : 0 ≤ (16 * K + 4 * √(20 * (F * (B + 1)))) * log n := by positivity
      nlinarith

end OracleCount.RegularSecond
