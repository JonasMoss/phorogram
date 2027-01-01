import Survey.BinNumber

/-! # Very small least widths

Theorem 8.4 of oracle/survey.md. If the least width is far below 1/n, a fit finds the closest pairs of observations and
puts a narrow bin around them. Then even the best number of bins for the sample is poor. The words are in
Counts.lean. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
variable {f : ℝ → ℝ}

/-- **Close pairs** (Theorem 8.4). Let f be a positive density that is not uniform. Let n²w be between n^κ and
n^(3/5-κ) for some κ > 0 and all large n. For every k ≤ 1/w take a fit with k bins of width at least w and a training
score within τ of the best, where (n²w)^(2/3) τ → 0. Then the mean of the least loss over k, times (n²w)^(2/3), tends to
3^(-1/3) ∫ |f'|^(2/3). -/
theorem close_pairs (hf : Density f) (hu : NotUniform f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    {w τ : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ᶠ n : ℕ in atTop, (n:ℝ)^κ ≤ n^2 * w n ∧ n^2 * w n ≤ (n:ℝ)^(3/5-κ))
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2 * w n)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {c : ∀ n, Fits (w n) n} (hc : ∀ n k, Fit (w n) (τ n) (c n k)) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2 * w n)^(2/3:ℝ) * ∫ X, hindsight f (c n) X ∂samples f n) atTop
      (𝓝 (3^(-1/3:ℝ) * ∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ))) := by
  -- the library asks for a perfect choice of k at every n, and it exists if 0 < w ≤ 1
  have hgood : ∀ᶠ n : ℕ in atTop, 0 < w n ∧ w n ≤ 1 := by
    filter_upwards [hw, eventually_ge_atTop 1] with n ⟨h1, h2⟩ hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 0 < (n:ℝ)^2 * w n := (Real.rpow_pos_of_pos (by linarith) _).trans_le h1
    have h4 : (n:ℝ)^(3/5-κ) ≤ (n:ℝ)^2 := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn' (by push_cast; linarith)
    exact ⟨pos_of_mul_pos_right h3 (by positivity), by nlinarith⟩
  have key (n : ℕ) : ∃ (v t : ℝ) (a : Fits v n) (K : Sample n → Numbers v),
      OracleCount.CountCurve.Fits v t a ∧ OracleCount.CountCurve.PerfectChoice f a K ∧
      (0 < w n ∧ w n ≤ 1 → v = w n ∧ t = τ n ∧ hindsight f a = hindsight f (c n)) := by
    by_cases h : 0 < w n ∧ w n ≤ 1
    · have hF := fits_iff.mp (hc n)
      have : Nonempty (Numbers (w n)) := ⟨⟨1, le_rfl, by simpa using h.2⟩⟩
      have : Finite (Numbers (w n)) := OracleCount.BinNumber.numbers_finite h.1
      obtain ⟨K, h1, h2⟩ := OracleCount.CountCurve.exists_least
        (S := fun X k => OracleCount.FrequencyRule.score X (OracleCount.BinNumber.cutBins (c n k X)) +
          OracleCount.CountCurve.meanGap f (c n) k) fun k => (hF.score_meas h.1 k).add_const _
      exact ⟨w n, τ n, c n, K, hF, ⟨h1, h2⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨a, K, h1, h2⟩ := OracleCount.CountCurve.exists_perfect f n one_pos le_rfl one_pos
      exact ⟨1, 1, a, K, h1, h2, fun h' => absurd h' h⟩
  choose v t a K h1 h2 h3 using key
  have H := (OracleCount.ShortBins.perfect_short (w := v) (τ := t) (c := a) (K := K) hf.h1 hpos hu hκ
    (by filter_upwards [hw, hgood] with n h4 h5; rw [(h3 n h5).1]; exact h4)
    (hτ.congr' (by filter_upwards [hgood] with n h5; rw [(h3 n h5).1, (h3 n h5).2.1])) h1 h2).2.2
  have e : (∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ)) / 3^(1/3:ℝ) =
      3^(-1/3:ℝ) * ∫ x in (0:ℝ)..1, |deriv f x|^(2/3:ℝ) := by
    rw [neg_div, Real.rpow_neg (by norm_num), div_eq_inv_mul]
  rw [e] at H
  refine H.congr' ?_
  filter_upwards [hgood] with n h5
  obtain ⟨h6, -, h7⟩ := h3 n h5
  refine congrArg₂ _ (by rw [h6]) ?_
  rw [samples_eq, ← h7, funext (hindsight_eq (a n))]

end Survey
