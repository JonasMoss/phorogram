import HoldOut.Example

/-! # A validation set of size ⌊n / log n⌋ meets the conditions of the hold-out theorems

`log_size_ratio` and `log_size_large` are the conditions of `hold_out`, `log_size_large_short` is the one of
`hold_out_short`. `hold_out_log` and `hold_out_short_log` state the theorems for this size. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.HoldOut
open BinNumber FrequencyRule SharpRisk GeneralPilot CountCurve

/-- The size of the validation set, ⌊n / log n⌋. -/
def logSize (n : ℕ) : ℕ := ⌊(n:ℝ)/Real.log n⌋₊

theorem log_size_le (n : ℕ) : logSize n ≤ n := by
  unfold logSize
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n
    · simp
    · simp
    · refine Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr ?_)
      have := Real.log_two_gt_d9
      push_cast
      rw [div_lt_iff₀ (by linarith)]
      linarith
  · have h1 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have : (3:ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    exact Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg n) h1)

theorem log_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The training part has almost all observations: (n - v)/n → 1. -/
theorem log_size_ratio : Tendsto (fun n : ℕ => ((n-logSize n:ℕ):ℝ)/n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (logSize n:ℝ)/n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (tendsto_inv_atTop_zero.comp log_top)
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    simp only [Function.comp]
    rw [div_le_iff₀ hn', inv_mul_eq_div]
    exact Nat.floor_le (by positivity)
  have h2 := h1.const_sub 1
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_sub (log_size_le n)]; field_simp

theorem half_le : ∀ᶠ n : ℕ in atTop, (n:ℝ)/(2*Real.log n) ≤ logSize n := by
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)^(1:ℝ)/Real.log n) atTop atTop := by
    have h2 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    refine Tendsto.congr (fun n : ℕ => inv_div _ _) (Tendsto.comp (g := fun x : ℝ => (Real.log x/x^(1:ℝ))⁻¹)
      (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨h2, ?_⟩)) tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) _)
  filter_upwards [h0.eventually_ge_atTop 2] with n h2
  rw [Real.rpow_one] at h2
  have h4 := Nat.lt_floor_add_one ((n:ℝ)/Real.log n)
  have h5 : (n:ℝ)/(2*Real.log n) = (n:ℝ)/Real.log n/2 := by rw [div_div, mul_comm]
  unfold logSize
  linarith

/-- A power beats the third power of the logarithm. -/
theorem cube_top {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ => (n:ℝ)^a/Real.log n^3) atTop atTop := by
  have h2 := ((isLittleO_log_rpow_atTop (show (0:ℝ) < a/3 by positivity)).tendsto_div_nhds_zero).pow 3
  rw [zero_pow three_ne_zero] at h2
  have h3 : Tendsto (fun x : ℝ => ((Real.log x/x^(a/3))^3)⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨h2, ?_⟩)
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact pow_pos (div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) _)) 3
  refine (h3.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp]
  rw [div_pow, inv_div, ← Real.rpow_natCast ((n:ℝ)^(a/3)), ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 2; push_cast; ring

/-- The condition of `hold_out`: v/(n^(2/3) log n) → ∞. -/
theorem log_size_large : Tendsto (fun n : ℕ => (logSize n:ℝ)/((n:ℝ)^(2/3:ℝ)*Real.log n)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((cube_top (show (0:ℝ) < 1/3 by norm_num)).atTop_div_const two_pos)
  filter_upwards [half_le, eventually_gt_atTop 0, log_top.eventually_ge_atTop 1] with n h1 hn hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h5 : (n:ℝ) = (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/3:ℝ) := by rw [← Real.rpow_add hn']; norm_num
  calc (n:ℝ)^(1/3:ℝ)/Real.log n^3/2 ≤ (n:ℝ)^(1/3:ℝ)/Real.log n^2/2 := by gcongr; norm_num
    _ = ((n:ℝ)^(2/3:ℝ)*(n:ℝ)^(1/3:ℝ))/(2*Real.log n)/((n:ℝ)^(2/3:ℝ)*Real.log n) := by field_simp
    _ ≤ _ := by rw [← h5]; gcongr

/-- The condition of `hold_out_short`: v (n²w)^(1/3)/(n log² n) → ∞, as soon as n²w ≥ n^κ for some κ > 0. -/
theorem log_size_large_short {κ : ℝ} {w : ℕ → ℝ} (hκ : 0 < κ)
    (hr : ∀ᶠ n : ℕ in atTop, (n:ℝ)^κ ≤ n^2*w n) :
    Tendsto (fun n : ℕ => (logSize n:ℝ)*((n:ℝ)^2*w n)^(1/3:ℝ)/(n*Real.log n^2)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((cube_top (show (0:ℝ) < κ/3 by positivity)).atTop_div_const two_pos)
  filter_upwards [half_le, hr, eventually_gt_atTop 0, log_top.eventually_ge_atTop 1] with n h1 h2 hn hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h3 : (n:ℝ)^(κ/3) ≤ ((n:ℝ)^2*w n)^(1/3:ℝ) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) h2 (by norm_num))
    rw [← Real.rpow_mul hn'.le]; congr 1; ring
  calc (n:ℝ)^(κ/3)/Real.log n^3/2 = (n:ℝ)/(2*Real.log n)*(n:ℝ)^(κ/3)/(n*Real.log n^2) := by field_simp
    _ ≤ _ := by gcongr

variable {f : ℝ → ℝ} {κ : ℝ} {w τ : ℕ → ℝ}

/-- `hold_out` when the last ⌊n / log n⌋ observations validate and the others train. -/
theorem hold_out_log (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0))
    (hd : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop) (hτ : ∀ n, 0 ≤ τ n)
    (hτ1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hτ2 : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0))
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    {a : ∀ n, ∀ k : Numbers (w n), (Fin (n-logSize n) → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (ha : ∀ n, Fits (w n) (τ n) (a n))
    {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}
    (hK : ∀ n, Rule (a n) (cut n (logSize n) (log_size_le n)) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (a n) (K n X) (train (cut n (logSize n) (log_size_le n)) X)
      ∂sampleLaw f n) / ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) :=
  hold_out h hne hw hw0 hd hτ hτ1 hτ2 (fun n => cut_injective n _ (log_size_le n)) log_size_ratio
    log_size_large hc ha hK

/-- `hold_out_short` when the last ⌊n / log n⌋ observations validate and the others train. -/
theorem hold_out_short_log (h : H1Density f) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hκ : 0 < κ) (hw : ∀ n, 0 < w n)
    (hr : ∀ᶠ n : ℕ in atTop, (n:ℝ)^κ ≤ n^2*w n ∧ n^2*w n ≤ (n:ℝ)^(3/5-κ)) (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    {a : ∀ n, ∀ k : Numbers (w n), (Fin (n-logSize n) → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (ha : ∀ n, Fits (w n) (τ n) (a n))
    {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}
    (hK : ∀ n, Rule (a n) (cut n (logSize n) (log_size_le n)) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (a n) (K n X) (train (cut n (logSize n) (log_size_le n)) X)
      ∂sampleLaw f n) / ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) :=
  hold_out_short h hpos hne hκ hw hr hτ0 hτ (fun n => cut_injective n _ (log_size_le n)) log_size_ratio
    (log_size_large_short hκ (hr.mono fun _ h => h.1)) hc ha hK

end OracleCount.HoldOut
