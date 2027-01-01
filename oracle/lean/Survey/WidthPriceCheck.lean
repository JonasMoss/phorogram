import Survey.WidthPrice

/-! The hypotheses of `Survey.WidthPrice` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/WidthPriceCheck.lean`. -/

open MeasureTheory Set Filter Survey
open scoped Topology

theorem line_slope : Slope line where
  smooth := by unfold line; fun_prop
  mass := line_density.mass
  pos x hx := by unfold line; linarith [hx.1]
  slope x _ := by
    have : deriv line x = 1 := by unfold line; simp
    rw [this]; norm_num

/-- The width n^(-1/2) is a fast width. -/
theorem half_fast : Fast fun n : ℕ => (n:ℝ)^(-(1/2:ℝ)) :=
  let h := OracleCount.Penalised.Extreme.Fast.dense_half
  ⟨h.positive, h.gap_top, h.dense⟩

theorem half_dense_cube : Tendsto (fun n : ℕ => n * (n:ℝ)^(-(1/2:ℝ)) / Real.log n^3) atTop atTop := by
  have h := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ => x^(1/2:ℝ) / Real.log x^3) atTop atTop := by
    have h2 : ∀ᶠ x : ℝ in atTop, 0 < Real.log x^(3:ℝ) / x^(1/2:ℝ) := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      have := Real.log_pos hx
      positivity
    refine (tendsto_nhdsWithin_iff.mpr ⟨h, h2⟩).inv_tendsto_nhdsGT_zero.congr fun x => ?_
    simp only [Pi.inv_apply, inv_div]
    norm_cast
  refine (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : (n:ℝ) * (n:ℝ)^(-(1/2:ℝ)) = (n:ℝ)^(1/2:ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add hn']; norm_num
  simp only [Function.comp, this]

theorem half_width : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)^(-(1/2:ℝ)) ∧ (n:ℝ)^(-(1/2:ℝ)) ≤ 1 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)⟩

/-- For ½ + x, least squares and w = n^(-1/2): the price L costs three times the least limit, and the price
8 L costs four times the least limit. -/
example : ∃ B D : ∀ n, Sample n → Bins,
    let L := critical fun n : ℕ => (n:ℝ)^(-(1/2:ℝ))
    PriceRule line 1 (fun n => (n:ℝ)^(-(1/2:ℝ))) L (fun _ => 1) B ∧
    PriceRule line 1 (fun n => (n:ℝ)^(-(1/2:ℝ))) (fun n => 8 * L n) (fun _ => 1) D ∧
    InMean line (fun n X => (n / L n)^(2/3:ℝ) * loss line (hist X (B n X)))
      (3 * (1/(2*6^(1/3:ℝ)) * J line)) ∧
    InMean line (fun n X => (n / L n)^(2/3:ℝ) * loss line (hist X (D n X)))
      (4 * (1/(2*6^(1/3:ℝ)) * J line)) := by
  have hL := half_fast.small.eventually_gt_atTop 0
  obtain ⟨B, h1, h2⟩ := priceRule_exists zero_le_one half_width (hL.mono fun n h => h.le)
  obtain ⟨D, h3, h4⟩ := priceRule_exists zero_le_one half_width (price := fun n : ℕ =>
    8 * critical (fun n : ℕ => (n:ℝ)^(-(1/2:ℝ))) n) (hL.mono fun n h => by positivity)
  have hB : PriceRule line 1 _ _ (fun _ => 1) B := ⟨h1, h2.mono fun n h => ae_of_all _ h⟩
  have hD : PriceRule line 1 _ _ (fun _ => 1) D := ⟨h3, h4.mono fun n h => ae_of_all _ h⟩
  refine ⟨B, D, hB, hD, ?_, ?_⟩
  · have h := (price_loss line_slope zero_le_one (q := 1) (by norm_num) half_fast (fun _ => half_dense_cube)
      (tendsto_const_nhds.congr' (hL.mono fun n h => (div_self h.ne').symm)) hB).2 (.inr ⟨rfl, ?_⟩)
    · convert h using 2; norm_num
    · have h5 := (Real.tendsto_log_atTop.comp half_fast.small).const_mul_atTop (show (0:ℝ) < 5/3 by norm_num)
      refine (tendsto_neg_atTop_atBot.comp h5).congr fun n => ?_
      simp only [Function.comp]; ring
  · have h := (price_loss line_slope zero_le_one (q := 8) (by norm_num) half_fast (by norm_num)
      (tendsto_const_nhds.congr' (hL.mono fun n h => (mul_div_cancel_right₀ _ h.ne').symm)) hD).1
        (.inl (by norm_num))
    rwa [show (8:ℝ)^(2/3:ℝ) = 4 by
      rw [show (8:ℝ) = 2^(3:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num] at h

/-- With no price the scaled risk tends to infinity. -/
example : ∃ B : ∀ n, Sample n → Bins, PriceRule line 1 (fun n => (n:ℝ)^(-(1/2:ℝ))) (fun _ => 0) (fun _ => 1) B ∧
    Tendsto (fun n : ℕ => (n / critical (fun n : ℕ => (n:ℝ)^(-(1/2:ℝ))) n)^(2/3:ℝ) *
      ∫ X, loss line (hist X (B n X)) ∂samples line n) atTop atTop := by
  obtain ⟨B, h1, h2⟩ := priceRule_exists zero_le_one half_width (price := fun _ => 0) (.of_forall fun _ => le_rfl)
  have hB : PriceRule line 1 _ _ (fun _ => 1) B := ⟨h1, h2.mono fun n h => ae_of_all _ h⟩
  refine ⟨B, hB, (price_floor line_slope zero_le_one half_fast (.of_forall fun _ => le_rfl) hB).2.2 fun r hr => ?_⟩
  filter_upwards [half_fast.small.eventually_gt_atTop 0] with n h
  have : 0 < r := by linarith
  positivity

/-- `wide_fit` for ½ + x, w = n^(-1/3), likelihood and price 2, which is AIC. -/
theorem aic_example : ∃ (a : ℝ) (B : ∀ n, Sample n → Bins), IsRule B ∧
    (∀ᶠ n : ℕ in atTop, ∀ X, B n X ∈ wideBins ((n:ℝ)^(-(1/3:ℝ))) ∧ ∀ D ∈ wideBins ((n:ℝ)^(-(1/3:ℝ))),
      priced 0 2 X D ≤ priced 0 2 X (B n X) + 1) ∧
    HasRisk line (fun n X => loss line (hist X (B n X))) a := by
  have h3 : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)^(-(1/3:ℝ)) ∧ (n:ℝ)^(-(1/3:ℝ)) ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)⟩
  obtain ⟨B, h1, h2⟩ := priceRule_exists le_rfl h3 (price := fun _ => 2) (.of_forall fun _ => by norm_num)
  refine ⟨_, B, h1, h2, (wide_fit line_density line_notUniform le_rfl (by norm_num) one_pos (by norm_num)
    zero_le_one ?_ h1 h2).1⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_add hn']; norm_num

/-- There is a Brownian motion, so `slope_loss` is not empty. -/
example := slope_loss OracleCount.Penalised.Local.wiener_brownian 1 zero_le_two

#print axioms priceRule_exists
#print axioms slope_loss
#print axioms wide_fit
#print axioms price_loss
#print axioms price_floor
