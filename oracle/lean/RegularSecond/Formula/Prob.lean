module

public import RegularSecond.Formula.Floor
public import RegularSecond.Formula.Lower

/-! # The formula in probability (section 5)

The least loss is $\min_m[risk+noise]$. Up to a mesh of finitely many levels t, the best among the
N(t) numbers of bins with excess risk $t\gamma_n$ gains $\sqrt{\tfrac43\log N(t)/\log m_0}-t$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula

variable {f f' : ℝ → ℝ} {n m : ℕ}

theorem win_lev {T : ℕ} (hT : 2 ≤ T) (hb : 2 * (T:ℝ) ≤ bestCount f' n)
    (hl : 6 ≤ log (bestCount f' n)) : lev (bestCount f' n) (win f' T n).card ≤ 2 := by
  have h := win_card hT hb
  have hT' : (2:ℝ) ≤ T := by exact_mod_cast hT
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have h0 : (0:ℝ) < (win f' T n).card := (by positivity : 0 < b / T).trans_le h.1
  refine lev_le (by linarith) (by norm_num) ?_
  have h1 := log_le_log h0 h.2
  rw [log_mul (by norm_num) hb0.ne'] at h1
  have := log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
  linarith

/-- **No number of bins gains more than Φ_n.** -/
theorem value_upper (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∃ m, 0 < m ∧ lossAt f m X <
      unitRisk f n - (formulaValue f f' n + ε) * unitScale f f' n} ≤ ENNReal.ofReal ε := by
  classical
  set e := min (ε / 2) 1
  have he : 0 < e := by positivity
  have he1 : e ≤ ε / 2 := min_le_left _ _
  have he2 : e ≤ 1 := min_le_right _ _
  set K := ⌈3 / e⌉₊
  have hK : 3 ≤ K * e := by
    have := Nat.le_ceil (3 / e)
    rwa [div_le_iff₀ he] at this
  set η := min e (ε / (K + 3))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ e := min_le_left _ _
  have hη2 : (K + 3) * η ≤ ε := by
    calc _ ≤ (K + 3) * (ε / (K + 3)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨T, hT, hup⟩ := noise_upper hf hη
  have hT0 : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  obtain ⟨c, hc, C, hC, hgap⟩ := loss_gap hf (1 / T) (by positivity)
  filter_upwards [hup, hgap, scale_facts hf (max (2 * T) 6), value_facts hf one_pos,
    win_facts hf hT, eventually_ge_atTop ⌈C / η⌉₊]
    with n h1 h2 ⟨hn, hb1, hbT, hlb, hγ, _⟩ ⟨_, h3, h4, _⟩ ⟨_, h5⟩ h6
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 < bestCount f' n := by linarith
  have hCn : C / n ≤ η := by
    have := Nat.ceil_le.mp h6
    rw [div_le_iff₀ hη] at this
    rw [div_le_iff₀ hn']; linarith
  have hw2 := win_lev hT ((le_max_left _ _).trans hbT) ((le_max_right _ _).trans hlb)
  set b := bestCount f' n
  set γ := unitScale f f' n
  set U := unitRisk f n
  set Φ := formulaValue f f' n
  set W := win f' T n
  let S (k : ℕ) : Finset ℕ := W.filter fun m => riskAt f n m ≤ U + (k * e) * γ
  let E (S : Finset ℕ) : Set (Fin n → ℝ) := {X | ∃ m ∈ S, (lev b S.card + η) * γ < -noise f m X}
  have hE (k : ℕ) : sampleLaw f n (E (S k)) ≤ ENNReal.ofReal η := h1 _ (Finset.filter_subset _ _)
  have hSl {k m : ℕ} (hm : m ∈ S k) : lev b (S k).card ≤ Φ + k * e := by
    have h0 : (0:ℝ) ≤ k * e := by positivity
    obtain ⟨L, hL, hc⟩ := level_set hf hn (k * e)
    have h7 : S k ⊆ L := fun j hj => by
      rw [Finset.mem_filter] at hj
      exact (hL j).mpr ⟨(h5 j hj.1).2.2.2, hj.2⟩
    have h8 := h3 (k * e) h0
    have h9 : lev b (S k).card ≤ lev b (levelCount f f' n (k * e)) := by
      rw [← hc]
      refine lev_mono (log_pos hb1) ?_ (by exact_mod_cast Finset.card_le_card h7)
      exact_mod_cast Finset.card_pos.mpr ⟨m, hm⟩
    linarith
  have hsub : {X : Fin n → ℝ | ∃ m, 0 < m ∧ lossAt f m X < U - (Φ + ε) * γ} ⊆
      ({X | ¬ (Inside X ∧ ∀ m : ℕ, 0 < m → 1 / T * b < |(m:ℝ) - b| →
        U + c * ((m + b) / n) ≤ lossAt f m X)} ∪ E W) ∪ ⋃ k ∈ Finset.range (K + 1), E (S k) := by
    rintro X ⟨m, hm, hX⟩
    by_contra hc'
    simp only [mem_union, not_or, mem_iUnion, not_exists] at hc'
    obtain ⟨⟨a1, a2⟩, a3⟩ := hc'
    rw [mem_ofPred_eq, not_not] at a1
    obtain ⟨hin, a1⟩ := a1
    by_cases hmw : m ∈ W
    · have hr := unitRisk_le f n hm
      rw [lossAt_eq_noise hf hm hn hin] at hX
      set x := (riskAt f n m - U) / γ
      have hx0 : 0 ≤ x := div_nonneg (by linarith) hγ.le
      have hx : riskAt f n m = U + x * γ := by simp only [x]; field_simp; ring
      rcases le_or_gt x (K * e) with hxK | hxK
      · set k := ⌈x / e⌉₊
        have hk : k ≤ K := Nat.ceil_le.mpr (by rwa [div_le_iff₀ he])
        have hk1 : x ≤ k * e := by
          have := Nat.le_ceil (x / e); rwa [div_le_iff₀ he] at this
        have hk2 : k * e < x + e := by
          have := Nat.ceil_lt_add_one (show 0 ≤ x / e by positivity)
          calc _ < (x / e + 1) * e := by gcongr
            _ = _ := by field_simp
        have hmS : m ∈ S k := Finset.mem_filter.mpr ⟨hmw, by rw [hx]; gcongr⟩
        have a4 : -noise f m X ≤ (lev b (S k).card + η) * γ := by
          by_contra h
          exact a3 k (Finset.mem_range.mpr (by omega)) ⟨m, hmS, not_le.mp h⟩
        have a5 : (lev b (S k).card + η) * γ ≤ (Φ + x + ε) * γ :=
          mul_le_mul_of_nonneg_right (by linarith [hSl hmS]) hγ.le
        rw [hx] at hX
        nlinarith
      · have a4 : -noise f m X ≤ (lev b W.card + η) * γ := by
          by_contra h
          exact a2 ⟨m, hmw, not_le.mp h⟩
        have a5 : (lev b W.card + η) * γ ≤ x * γ :=
          mul_le_mul_of_nonneg_right (by linarith) hγ.le
        have a6 : 0 ≤ (Φ + ε) * γ := by positivity
        rw [hx] at hX
        linarith
    · have h7 : 1 / T * b < |(m:ℝ) - b| := by
        rw [mem_win (by omega) hb0, Near, not_le] at hmw
        rw [one_div, inv_mul_lt_iff₀ hT0]; exact hmw
      have h8 := a1 m hm h7
      have h9 : 0 ≤ c * ((m + b) / n) := by positivity
      have a6 : 0 ≤ (Φ + ε) * γ := by positivity
      linarith
  have hsum : sampleLaw f n (⋃ k ∈ Finset.range (K + 1), E (S k)) ≤
      ENNReal.ofReal ((K + 1) * η) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => hE k).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  calc _ ≤ _ := measure_mono hsub
    _ ≤ (ENNReal.ofReal η + ENNReal.ofReal η) + ENNReal.ofReal ((K + 1) * η) :=
      (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add (h2.trans (ENNReal.ofReal_le_ofReal hCn)) (h1 W subset_rfl))) hsum)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- One number of bins with nearly the least risk, whose loss is close to its risk in mean. -/
theorem good_point (hf : UnitH1 f f') {δ ε : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ m, 0 < m ∧ riskAt f n m ≤ unitRisk f n + δ * unitScale f f' n ∧
      ∫ X, |lossAt f m X - riskAt f n m| ∂sampleLaw f n ≤ ε * unitScale f f' n := by
  obtain ⟨T, hT, h⟩ := point_mean hf hε
  filter_upwards [h, level_window hf (show 0 < T by omega), unitRisk_two hf, scale_small hf one_pos,
    scale_facts hf 1] with n h1 h2 h3 h4 ⟨_, _, _, _, hγ, _⟩
  obtain ⟨m, hm, hr⟩ := exists_risk f n (show 0 < δ * unitScale f f' n by positivity)
  have hr2 : riskAt f n m ≤ unitRisk f n + 2 * unitScale f f' n := hr.trans (by gcongr)
  exact ⟨m, hm, hr, h1 m (h2 m hm hr2) (by linarith)⟩

/-- **Some number of bins gains nearly Φ_n.** -/
theorem value_lower (hf : UnitH1 f f') {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ∀ m, 0 < m → unitRisk f n - (formulaValue f f' n - ε) * unitScale f f' n <
      lossAt f m X} ≤ ENNReal.ofReal ε := by
  have hd : 0 < 3 / 4 * (ε / 4) ^ 2 := by positivity
  obtain ⟨T, hT, hlow⟩ := noise_lower hf (show 0 < ε / 4 by positivity) hd
  filter_upwards [hlow, good_point hf (show 0 < ε / 4 by positivity) (by linarith)
    (show 0 < ε * (ε / 4) by positivity), scale_facts hf 1, value_facts hf one_pos,
    level_window hf (show 0 < T by omega), level_le hf one_pos]
    with n h1 ⟨m, hm, hr, hD⟩ ⟨hn, hb1, _, hlb, hγ, _⟩ ⟨_, h3, h4, _⟩ h5 h6
  have := hf.isProbability_sample n
  set b := bestCount f' n
  set γ := unitScale f f' n
  set U := unitRisk f n
  set Φ := formulaValue f f' n with hΦ
  have hb0 : 0 < b := by linarith
  rcases le_or_gt Φ (ε / 2) with hs | hs
  · -- the value is small: one number of bins is enough
    have hi := (((integrable_lossAt hf hm hn).sub (integrable_const (riskAt f n m))).abs)
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw f n)
      (.of_forall fun X => abs_nonneg (lossAt f m X - riskAt f n m)) hi (ε / 4 * γ)
    have h7 : (sampleLaw f n).real {X | ε / 4 * γ ≤ |lossAt f m X - riskAt f n m|} ≤ ε := by
      refine le_of_mul_le_mul_left ((hM.trans hD).trans_eq ?_) (show 0 < ε / 4 * γ by positivity)
      ring
    refine le_trans (measure_mono fun X hX => ?_) ((ofReal_measureReal (by finiteness)).symm.trans_le
      (ENNReal.ofReal_le_ofReal h7))
    have h8 := hX m hm
    have h9 := le_abs_self (lossAt f m X - riskAt f n m)
    have : Φ * γ ≤ ε / 2 * γ := by gcongr
    change ε / 4 * γ ≤ _
    linarith
  · have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
    obtain ⟨⟨t, ht⟩, htΦ⟩ := exists_lt_of_lt_ciSup (show Φ - ε / 4 < formulaValue f f' n by
      rw [← hΦ]; linarith)
    change Φ - ε / 4 < lev b (levelCount f f' n t) - t at htΦ
    have ht2 : t ≤ 2 := by
      by_contra h
      have := (h6 t ht).2 (not_le.mp h).le
      linarith
    obtain ⟨S, hS, hc⟩ := level_set hf hn t
    rw [← hc] at htΦ
    have hSW : S ⊆ win f' T n := fun m hm => by
      obtain ⟨a, h⟩ := (hS m).mp hm
      exact h5 m a (h.trans (by gcongr))
    have hSc : b ^ (3 / 4 * (ε / 4) ^ 2) ≤ S.card := by
      have h7 : ε / 4 < lev b S.card := by linarith
      have h8 := (lt_sqrt (by positivity)).mp h7
      have hlb0 : 0 < log b := by linarith
      rw [← mul_div_assoc, lt_div_iff₀ hlb0] at h8
      have h9 : 0 < log (S.card:ℝ) := by
        have : 0 < (ε / 4) ^ 2 * log b := by positivity
        linarith
      have h10 : (0:ℝ) < S.card := by
        rcases (Nat.cast_nonneg (α := ℝ) S.card).eq_or_lt with h | h
        · rw [← h, log_zero] at h9; exact absurd h9 (lt_irrefl _)
        · exact h
      rw [← log_le_log_iff (by positivity) h10, log_rpow hb0]
      linarith
    refine le_trans (measure_mono_ae ?_) ((h1 S hSW hSc).trans
      (ENNReal.ofReal_le_ofReal (by linarith)))
    filter_upwards [hf.ae_mem n] with X hin hX m hm
    obtain ⟨a, h⟩ := (hS m).mp hm
    have h7 := hX m a
    rw [lossAt_eq_noise hf a hn hin] at h7
    have h8 : (Φ - ε / 4) * γ < (lev b S.card - t) * γ := by gcongr
    have : 0 < ε * γ := by positivity
    change -noise f m X < (lev b S.card - ε / 4) * γ
    linarith

end OracleCount.RegularSecond.Formula
