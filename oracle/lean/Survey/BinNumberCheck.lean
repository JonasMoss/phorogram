import Survey.BinNumber
import HoldOut.Example
import ShortBins.ChargeExample
import FactorFour.Example
import ClosePair.Main

/-! The hypotheses of `Survey.BinNumber` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/BinNumberCheck.lean`. -/

open MeasureTheory Set Filter Survey OracleCount
open scoped Topology

theorem line_pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < line x := fun x hx => by unfold line; linarith [hx.1]

theorem line_smooth : ContDiffOn ℝ 1 line (Icc 0 1) := by unfold line; fun_prop

/-- Fits exist for every least width and every positive tolerance. -/
theorem fits_exist (n : ℕ) {w τ : ℝ} (hw : 0 < w) (hτ : 0 < τ) :
    ∃ c : Survey.Fits w n, ∀ k, Fit w τ (c k) := by
  choose c h1 h2 using fun k : Survey.Numbers w => BinNumber.exists_nearBest n hw k.2.1 k.2.2 hτ
  exact ⟨c, fun k => fit_iff.mpr ⟨h1 k, h2 k⟩⟩

theorem width_pos (p : ℝ) (n : ℕ) : 0 < ((n:ℝ)+1)^p := Real.rpow_pos_of_pos (by positivity) _

theorem width_le {p : ℝ} (hp : p ≤ 0) (n : ℕ) : ((n:ℝ)+1)^p ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) hp

/-- w = (n+1)^(-1/2) with the tolerance 1/(n+1) is in the first range. -/
theorem range_middle : Range line (fun n => ((n:ℝ)+1)^(-(1/2):ℝ)) fun n => 1/((n:ℝ)+1) := by
  obtain ⟨h1, -, h2, h3, h4⟩ := ScanCount.half_widths
  exact .middle line_smooth h1 h2 h3 h4

/-- w = (n+1)^(-3/2) with the tolerance 1/(n+1) is in the second range. -/
theorem range_short : Range line (fun n => ((n:ℝ)+1)^(-(3/2):ℝ)) fun n => 1/((n:ℝ)+1) := by
  have hr : ShortBins.InRange (1/20) fun n : ℕ => ((n:ℝ)+1)^(-(3/2):ℝ) :=
    ⟨by norm_num, ShortBins.width_example⟩
  refine .short (1/20) (by norm_num) ShortBins.width_example ?_
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (hr.power (a := 2/3) (b := 1) (by norm_num) (by norm_num))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold ShortBins.uu
  rw [Real.rpow_neg_one, one_div]; gcongr; linarith

/-- The perfect correction and hindsight, for every width (n+1)^p, p ≤ 0, in a range. -/
theorem perfect_example {p : ℝ} (hp : p ≤ 0)
    (h : Range line (fun n => ((n:ℝ)+1)^p) fun n => 1/((n:ℝ)+1)) :
    ∃ (c : ∀ n : ℕ, Survey.Fits (((n:ℝ)+1)^p) n) (K : ∀ n, Sample n → Survey.Numbers (((n:ℝ)+1)^p)),
      Matches line (fun n X => loss line (fitted (c n (K n X)) X)) fun n => Survey.hindsight line (c n) := by
  choose c K hc hK using fun n : ℕ => CountCurve.exists_perfect line n (width_pos p n) (width_le hp n)
    (τ := 1/((n:ℝ)+1)) (by positivity)
  exact ⟨c, K, perfect_matches line_density line_notUniform line_pos (width_pos p) (fun n => by positivity) h
    (fun n => fits_iff.mpr (hc n)) fun n => (perfect_iff line_density).mpr (hK n)⟩

example := perfect_example (by norm_num) range_middle
example := perfect_example (by norm_num) range_short

/-- Hold-out with about n/log n observations for validation, in both ranges. -/
theorem held_out_example {p : ℝ} (hp : p ≤ 0)
    (h : Range line (fun n => ((n:ℝ)+1)^p) fun n => 1/((n:ℝ)+1)) :
    ∃ (b v : ℕ → ℕ) (hbv : ∀ n, b n + v n ≤ n) (c : ∀ n : ℕ, Survey.Fits (((n:ℝ)+1)^p) n)
      (a : ∀ n : ℕ, Survey.Fits (((n:ℝ)+1)^p) (b n)) (K : ∀ n, Sample n → Survey.Numbers (((n:ℝ)+1)^p)),
      Matches line (fun n X => loss line (fitted (a n (K n X)) (train (hbv n) X)))
        fun n => Survey.hindsight line (c n) := by
  let v (n : ℕ) : ℕ := min n ⌊(n:ℝ) / Real.log n⌋₊
  have hbv (n : ℕ) : (n - v n) + v n ≤ n := (Nat.sub_add_cancel (min_le_left _ _)).le
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => ((n - v n : ℕ):ℝ)/n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (v n:ℝ)/n) atTop (𝓝 0) := by
      refine squeeze_zero' (.of_forall fun n => by positivity) ?_ hlog.inv_tendsto_atTop
      filter_upwards [eventually_gt_atTop 1] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn)
      have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
      rw [div_le_iff₀ hn', Pi.inv_apply, inv_mul_eq_div]
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    have h2 := h1.const_sub 1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Nat.cast_sub (min_le_left _ _), sub_div, div_self hn']
  have hv : ∀ᶠ n : ℕ in atTop, 1/2 * ((n:ℝ) / Real.log n) ≤ v n := by
    have h3 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
      h3.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with n hn h1 h4
    have hn' : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn)
    simp only [Function.comp, id] at h4
    rw [div_le_iff₀ hn'] at h4
    have h2 : (n:ℝ)/Real.log n ≤ n := div_le_self hn'.le h1
    have h5 : 2 ≤ (n:ℝ)/Real.log n := by rw [le_div_iff₀ (by linarith)]; linarith
    simp only [v, Nat.cast_min]
    exact le_min (by linarith) (by linarith [Nat.lt_floor_add_one ((n:ℝ)/Real.log n)])
  choose c hc using fun n : ℕ => fits_exist n (width_pos p n) (τ := 1/((n:ℝ)+1)) (by positivity)
  choose a ha using fun n : ℕ => fits_exist (n - v n) (width_pos p n) (τ := 1/((n:ℝ)+1)) (by positivity)
  choose K hK using fun n : ℕ => HoldOut.exists_rule line_density.h1 (width_pos p n) (width_le hp n)
    (fits_iff.mp (ha n)) (places (hbv n))
  exact ⟨_, v, hbv, c, a, K, held_out_matches line_density line_notUniform line_pos (width_pos p)
    (fun n => by positivity) h hbv hb (by norm_num) hv hc ha fun n => heldOut_iff.mpr (hK n)⟩

example := held_out_example (by norm_num) range_middle
example := held_out_example (by norm_num) range_short

/-- Closest to the spline, for the fits at the least width 1/(n+1). -/
example : ∃ (c : ∀ n : ℕ, Survey.Fits (((n:ℝ)+1)^(-1:ℝ)) n)
    (K : ∀ n, Sample n → Survey.Numbers (((n:ℝ)+1)^(-1:ℝ))),
    Matches line (fun n X => loss line (fitted (c n (K n X)) X)) fun n => Survey.hindsight line (c n) := by
  have hw := width_pos (-1)
  have hw1 := width_le (show (-1:ℝ) ≤ 0 by norm_num)
  obtain ⟨c, K, h1, h2, h3⟩ := BinNumber.exists_fits (fun n => ⟨hw n, hw1 n⟩)
    (τ := fun n => 1/((n:ℝ)+1)) (fun n => by positivity)
  have : ∀ n : ℕ, Finite (Survey.Numbers (((n:ℝ)+1)^(-1:ℝ))) := fun n => BinNumber.numbers_finite (hw n)
  have : ∀ n : ℕ, Nonempty (Survey.Numbers (((n:ℝ)+1)^(-1:ℝ))) := fun n =>
    ⟨⟨1, le_rfl, by simpa using hw1 n⟩⟩
  refine ⟨c, K, spline_matches line_density line_notUniform h1 (fun n k X => (h2 n k X).wide.first)
    (fun n k X => (h2 n k X).wide.last) (fun n k X => ((h2 n k X).wide.cuts (hw n)).mono) ?_
    fun n => ⟨(h3 n).meas, fun X k => ?_⟩⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [samples_eq, funext (hindsight_eq (c n))]
    exact BinNumber.hindsight_integrable line_density.h1 hn ⟨hw n, hw1 n⟩ (h1 n)
      fun k X => (h2 n k X).wide
  · rw [loss_fitted, loss_fitted]; exact (h3 n).closest X k

/-- The charge at the least width 1/(1000 (n+1)²). -/
example : ∃ (c : ∀ n : ℕ, Survey.Fits (1/(1000*((n:ℝ)+1)^2)) n)
    (K : ∀ n, Sample n → Survey.Numbers (1/(1000*((n:ℝ)+1)^2))),
    (∀ n, Minimizes (charged (c n)) (K n)) ∧
    Matches line (fun n X => loss line (fitted (c n (K n X)) X)) fun n => Survey.hindsight line (c n) := by
  obtain ⟨c, K, -, h2, h3⟩ := ShortBins.linear_charge
  refine ⟨c, K, fun n => charged_iff.mpr (h2 n), ?_⟩
  rw [matches_iff]
  simp only [loss_fitted, hindsight_eq]
  exact h3

/-- `gap_four` for ½ + x and k bins of width at least w < 1/k. -/
example {k : ℕ} {w : ℝ} (hk : 2 ≤ k) (hw : 0 < w) (hw' : w < 1/k) : ∃ s : Fin (k+1) → ℝ, BestCuts line w s := by
  have h := FactorFour.tilt_best (a := 1/2) (by norm_num) (by norm_num) (by omega : 0 < k) hw hw'
  rw [← ClosePair.line_eq] at h
  exact ⟨_, (bestCuts_iff hw).mpr h⟩

/-- The conclusion of `gap_four` for ½ + x and fits that exist. -/
example {k : ℕ} {w : ℝ} (hk : 2 ≤ k) (hw : 0 < w) (hw' : w < 1/k) :
    ∃ m > 0, ∃ T : ∀ n, Sample n → Fin (k+1) → ℝ, (∀ n : ℕ, Fit w (1/((n:ℝ)+1)) (T n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * gap line (T n)) atTop (𝓝 (4 * m)) := by
  have h := FactorFour.tilt_best (a := 1/2) (by norm_num) (by norm_num) (by omega : 0 < k) hw hw'
  rw [← ClosePair.line_eq] at h
  obtain ⟨m, hm, H⟩ := gap_four line_density line_smooth line_pos hw hk ((bestCuts_iff hw).mpr h)
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkw : k * w ≤ 1 := by rw [lt_div_iff₀ hk'] at hw'; linarith
  choose c hc using fun n : ℕ => fits_exist n hw (τ := 1/((n:ℝ)+1)) (by positivity)
  refine ⟨m, hm, fun n => c n ⟨k, by omega, hkw⟩, fun n => hc n _, (H _ _ ?_ fun n => hc n _).2⟩
  exact ScanCount.half_widths.2.2.2.1

/-- `gap_two` for ½ + x and two equal bins. -/
example {n : ℕ} (hn : 0 < n) := gap_two (n := n) line_density line_smooth line_pos (w := 1/2) (by norm_num)
  (s := ![0, 1/2, 1]) ⟨rfl, rfl, fun j => by fin_cases j <;> norm_num [Fin.succ, Fin.castSucc]⟩ hn

/-- The perfect correction at n = 200 and w = 1/(1000 · 200²). -/
example : ∃ (c : Survey.Fits (1/(1000*(200:ℕ)^2) : ℝ) 200)
    (K : Sample 200 → Survey.Numbers (1/(1000*(200:ℕ)^2) : ℝ)),
    ∫ X, Survey.hindsight line c X ∂samples line 200 ≤ 1/12 ∧
      5/3 ≤ ∫ X, loss line (fitted (c (K X)) X) ∂samples line 200 := by
  obtain ⟨c, K, hc, hK⟩ := CountCurve.exists_perfect line 200 (w := 1/(1000*(200:ℕ)^2)) (τ := 1/(200:ℕ))
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := perfect_fails le_rfl (by norm_num) le_rfl le_rfl (fits_iff.mpr hc)
    ((perfect_iff line_density).mpr hK)
  exact ⟨c, K, h1.2, h2.2⟩

example (c : ∀ n : ℕ, Survey.Fits (((n:ℝ)+1)^(-(1/2):ℝ)) n)
    (hc : ∀ (n : ℕ) k, Fit (((n:ℝ)+1)^(-(1/2):ℝ)) (1/((n:ℝ)+1)) (c n k)) :=
  hindsight_beaten line_density line_notUniform line_pos (width_pos _) (fun n => by positivity) range_middle
    ScanCount.half_widths.2.1 hc

#print axioms gap_four
#print axioms gap_two
#print axioms perfect_matches
#print axioms held_out_matches
#print axioms spline_matches
#print axioms charged_matches
#print axioms Survey.perfect_fails
#print axioms hindsight_beaten
