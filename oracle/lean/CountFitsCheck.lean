import CountFits

/-! Checks for the family of many sharp fits from grid counts. Run with
`lake env lean oracle/lean/CountFitsCheck.lean`. -/
open OracleCount OracleCount.CountFits OracleCount.ManyFits OracleCount.GeneralPilot OracleCount.SharpRisk
open MeasureTheory Filter
open scoped Topology

/-- The next power of two above n^(5/12). -/
noncomputable def dyadic (n : ℕ) : ℕ := 2^Nat.clog 2 ⌈(n:ℝ)^(5/12:ℝ)⌉₊

theorem dyadic_ge (n : ℕ) : (n:ℝ)^(5/12:ℝ) ≤ dyadic n :=
  (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)

theorem dyadic_le {n : ℕ} (hn : 0 < n) : (dyadic n:ℝ) ≤ 4*(n:ℝ)^(5/12:ℝ) := by
  have h1 : (1:ℝ) ≤ (n:ℝ)^(5/12:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h2 : (⌈(n:ℝ)^(5/12:ℝ)⌉₊:ℝ) < (n:ℝ)^(5/12:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  rcases Nat.lt_or_ge 1 ⌈(n:ℝ)^(5/12:ℝ)⌉₊ with h|h
  · have h3 := Nat.pow_pred_clog_lt_self 2 h
    have h4 : dyadic n = 2*2^(Nat.clog 2 ⌈(n:ℝ)^(5/12:ℝ)⌉₊).pred := by
      rw [← pow_succ',← Nat.succ_eq_add_one,Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)]
      rfl
    have h5 : (dyadic n:ℝ) ≤ 2*⌈(n:ℝ)^(5/12:ℝ)⌉₊ := by rw [h4]; exact_mod_cast Nat.mul_le_mul_left 2 h3.le
    linarith
  · have : dyadic n = 1 := by rw [dyadic,Nat.clog_of_right_le_one h,pow_zero]
    rw [this]; push_cast; linarith

open scoped Classical in
/-- The linear density 1/2 + x, the dyadic grid above n^(5/12), and more than exp(n^(1/4)) different
histograms. -/
example : ∃ A : ∀ n : ℕ, (Fin (dyadic n) → ℕ) → Finset Bins,
    (∀ n (X : Fin n → ℝ), (A n (counts (dyadic n) X)).Nonempty ∧ ∀ C ∈ A n (counts (dyadic n) X), PartitionOn (OnGrid (dyadic n)) C) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*∫ X, worst density X (A n (counts (dyadic n) X)) ∂sampleLaw density n) atTop
      (𝓝 (sharpC*∫ x in (0:ℝ)..1, (density x*|deriv density x|)^(2/3:ℝ))) ∧
    Tendsto (fun n : ℕ => (sampleLaw density n).real
      {X | ⌈Real.exp ((n:ℝ)^(1/4:ℝ))⌉₊ ≤ ((A n (counts (dyadic n) X)).image (fit X)).card}) atTop (𝓝 1) := by
  have hz {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ => (n:ℝ)^(-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have hi {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨A,h1,h2⟩ := many_count_fits (p := fun n => ⌈Real.exp ((n:ℝ)^(1/4:ℝ))⌉₊) (G := dyadic)
    (by
      refine squeeze_zero' (Eventually.of_forall fun n =>
        div_nonneg (Real.log_natCast_nonneg _) (by positivity)) ?_
        (by simpa using (hz (show (0:ℝ) < 1/12 by norm_num)).const_mul 2)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have h1 : (1:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      have h2 : (⌈Real.exp ((n:ℝ)^(1/4:ℝ))⌉₊:ℝ) ≤ Real.exp (2*(n:ℝ)^(1/4:ℝ)) := by
        have h3 := (Nat.ceil_lt_add_one (Real.exp_pos ((n:ℝ)^(1/4:ℝ))).le).le
        have h4 := Real.add_one_le_exp ((n:ℝ)^(1/4:ℝ))
        rw [two_mul,Real.exp_add]
        nlinarith
      have h3 := Real.log_le_log (by exact_mod_cast Nat.ceil_pos.mpr (Real.exp_pos _)) h2
      rw [Real.log_exp] at h3
      refine (div_le_div_of_nonneg_right h3 (by positivity)).trans_eq ?_
      rw [mul_div_assoc,← Real.rpow_sub hn']; norm_num)
    (fun n => by unfold dyadic; positivity)
    (by
      refine tendsto_atTop_mono' atTop ?_ (hi (show (0:ℝ) < 1/12 by norm_num))
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ (by positivity),← Real.rpow_add hn']
      refine le_of_eq_of_le ?_ (dyadic_ge n)
      norm_num)
    (by
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
        (by simpa using (hz (show (0:ℝ) < 1/4 by norm_num)).const_mul 4)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      refine (div_le_div_of_nonneg_right (dyadic_le hn) (by positivity)).trans_eq ?_
      rw [mul_div_assoc,← Real.rpow_sub hn']; norm_num)
  exact ⟨A,h1,(h2 density density_h1).2⟩

#check @count_rule
#check @many_count_fits
#print axioms count_rule
#print axioms many_count_fits
