module

public import RegularSecond.LineSpline.Reduce
public import RegularSecond.LineSpline.Interface
public import RegularSecond.LineFormula.Domain

/-! # The inputs from the noise bound and from the gap -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
open OracleCount.RegularSecond.Formula (lev lev_le)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {Ω U : Set ℝ} {f f' v : ℝ → ℝ} {C c : ℝ} {m n : ℕ}

theorem integer_mem (Ω : Set ℝ) : integerGrids ∈ lineFamilies Ω := .inr (.inr rfl)

/-- **The exceptional grids.** -/
theorem bad_likely (HN : NoiseUpperLine) (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (hc : 0 < c)
    (D : Dens U (U.indicator f) v C) (hv : v =ᵐ[volume] f') (he : U.indicator f =ᵐ[volume] f) :
    Likely f fun n X => ∀ m ∈ bad v C c n,
      riskAt f n m - 96 / 100 * lineScale f f' n ≤ lossAt f m X := by
  have hA := D.energy_pos
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he0, he1, heε⟩ : ∃ e > (0:ℝ), e ≤ 1 / 100 ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1 / 100, by norm_num, le_rfl, le_top⟩
    · have h0 := ENNReal.toReal_pos hε.ne' hne
      refine ⟨min (1 / 100) ε.toReal, by positivity, min_le_left _ _, ?_⟩
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ENNReal.ofReal_toReal hne).le
  obtain ⟨T, hT, hN⟩ := HN Ω hΩ f f' hf e he0
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  filter_upwards [hN, bad_card D hc, line_pos D, (tendsto_bestCount hA).eventually_ge_atTop (exp 1),
    (tendsto_bestCount_rpow hA (by norm_num : (0:ℝ) < 1 / 5)).eventually_ge_atTop (T:ℝ)]
    with n h1 h2 h3 h4 h5
  rw [← scale_congr he.symm hv.symm] at h3
  have eM : lineCount f' n = bestCount (pr v) n := by rw [pr_count, count_congr hv.symm]
  rw [eM] at h1
  set M := bestCount (pr v) n
  have hM : 0 < M := (exp_pos 1).trans_le h4
  have hl : 1 ≤ log M := by rwa [le_log_iff_exp_le hM]
  have hsub (m : ℕ) (hm : m ∈ bad v C c n) : T * |(m:ℝ) - M| ≤ M := by
    have := mem_window.mp (mem_bad.mp hm).1
    calc (T:ℝ) * |(m:ℝ) - M| ≤ M ^ (1 / 5 : ℝ) * M ^ (3 / 4 + 1 / 20 : ℝ) := by gcongr
      _ = M := by rw [← rpow_add hM]; norm_num
  have hlev : lev M (bad v C c n).card ≤ 95 / 100 := by
    refine lev_le (by linarith) (by norm_num) ?_
    have : log ((bad v C c n).card : ℝ) ≤ 13 / 20 * log M := by
      rcases Nat.eq_zero_or_pos (bad v C c n).card with h0 | h0
      · rw [h0, Nat.cast_zero, log_zero]; positivity
      · rw [← log_rpow hM]; exact log_le_log (by exact_mod_cast h0) h2
    linarith
  refine (measure_mono fun X hX => ?_).trans ((h1 _ hsub).trans heε)
  simp only [mem_ofPred_eq, not_forall, not_le] at hX ⊢
  obtain ⟨m, hm, hlt⟩ := hX
  have h6 := mul_le_mul_of_nonneg_right (show lev M (bad v C c n).card + e ≤ 96 / 100 by linarith) h3.le
  exact ⟨m, hm, by linarith⟩

/-- **The gap.** Two integers have distance at least 1. -/
theorem tie_le (HG : GapLine) (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') :
    ∃ C : ℝ, 0 < C ∧ ∀ η ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
      sampleLaw f n {X | Tie f (η * (√(lineCount f' n) / (n * √(log n)))) X} ≤ ENNReal.ofReal (C * η) := by
  obtain ⟨C, hC⟩ := HG Ω hΩ f f' hf _ (integer_mem Ω)
  refine ⟨2 * |C| + 1, by positivity, fun η hη => ?_⟩
  filter_upwards [hC η hη (1 / 2) ⟨by norm_num, le_rfl⟩] with n h1
  refine (measure_mono fun X hX => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · obtain ⟨m, k, hm, hk, hmk, hbest, hle⟩ := hX
    set θ := η * (√(lineCount f' n) / (n * √(log n)))
    have hθ : 0 ≤ θ := mul_nonneg hη.1.le (by positivity)
    have : Nonempty integerGrids := ⟨⟨(1 / ((1:ℕ):ℝ), 0), 1, one_pos, rfl⟩⟩
    have h2 : lossAt f m X ≤ bestLoss integerGrids f X := le_ciInf fun ⟨G, j, hj, hG⟩ => by
      subst hG; exact hbest j hj
    refine ⟨_, ⟨m, hm, rfl⟩, _, ⟨k, hk, rfl⟩, ?_, ?_, ?_⟩
    · rw [gridDist]
      refine le_max_of_le_left ?_
      simp only [one_div_one_div]
      have : (1:ℤ) ≤ |(m:ℤ) - k| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hmk))
      have : (1:ℝ) ≤ |(m:ℝ) - k| := by exact_mod_cast this
      linarith
    · change lossAt f m X ≤ _; linarith
    · change lossAt f k X ≤ _; linarith
  · have := le_abs_self C
    have := hη.1
    have h3 : C * η ≤ |C| * η := by gcongr
    rw [show C * (η / (1 / 2)) = 2 * (C * η) by ring]
    linarith

end OracleCount.RegularSecond.LineSpline
