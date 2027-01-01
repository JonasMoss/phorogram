module

public import SquareRisk.Pilot.Point

/-! # The mean error on one interval (Lemma 4)

`cell_risk`: the mean error of a step that is used only if its square is at least the price is
at most a constant times the minimum of its true square and the price, plus a small term. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
open JumpRisk
variable {P : Measure ℝ} [IsProbabilityMeasure P] {m : ℕ} {s : Set ℝ} {φ φ' : ℝ → ℝ} {K a : ℝ}

/-- The mean of the small term. -/
def tiny (a N : ℝ) : ℝ := N * min (N ^ 2) (dec a N)

theorem tiny_nonneg (ha : 0 ≤ a) {N : ℝ} (hN : 0 ≤ N) : 0 ≤ tiny a N :=
  mul_nonneg hN (le_min (sq_nonneg _) (dec_pos ha hN).le)

theorem tiny_ge (ha : 0 ≤ a) {N : ℝ} (hN : 1 ≤ N) : N * dec a N ≤ tiny a N := by
  have := dec_le_one ha (zero_le_one.trans hN)
  rw [tiny, min_eq_right (this.trans (one_le_pow₀ hN))]

theorem few_mean (hs : MeasurableSet s) (hK : 0 < K) (ha : 0 ≤ a) {N : ℝ} (hN : 0 < N)
    (hNe : N = m * P.real s) :
    Integrable (fun Y => few K a N (num s Y)) (Measure.pi fun _ : Fin m => P) ∧
    ∫ Y : Fin m → ℝ, few K a N (num s Y) ∂Measure.pi (fun _ => P) ≤ 1000000 / K * tiny a N := by
  have hd := dec_pos ha hN.le
  have h1 := fun θ => num_exp (P := P) (m := m) hs θ
  simp only [← hNe] at h1
  unfold few
  by_cases c : N ≤ 1
  · simp only [ite_eq_left c]
    refine ⟨((num_exp_int hs _).const_mul _).const_mul _, ?_⟩
    rw [integral_const_mul, integral_const_mul]
    have e1 : Real.exp (N * (Real.exp (1 - Real.log N) - 1)) ≤ 21 := by
      rw [Real.exp_sub, Real.exp_log hN]
      have e2 : N * (Real.exp 1 / N - 1) ≤ 3 := by
        have : N * (Real.exp 1 / N - 1) = Real.exp 1 - N := by field_simp
        linarith [Real.exp_one_lt_d9]
      refine (Real.exp_le_exp.mpr e2).trans ?_
      have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [e3]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
    have e4 : dec a N * N ^ 3 ≤ tiny a N := by
      have h2 := dec_le_one ha hN.le
      have h3 : N ^ 2 ≤ 1 := pow_le_one₀ hN.le c
      rw [tiny, show dec a N * N ^ 3 = N * (dec a N * N ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (le_min (by nlinarith) (by nlinarith)) hN.le
    calc _ ≤ 38400 / K * dec a N * (N ^ 3 * 21) := by gcongr; exact (h1 _).trans e1
      _ = 806400 / K * (dec a N * N ^ 3) := by ring
      _ ≤ 1000000 / K * tiny a N := by gcongr; norm_num
  · simp only [ite_eq_right c]
    refine ⟨((num_exp_int hs _).mul_const _).const_mul _, ?_⟩
    rw [integral_const_mul, integral_mul_const]
    have e1 : Real.exp (N * (Real.exp 1 - 1)) * Real.exp (-(2*N)) ≤ 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_one_iff.mpr ?_
      nlinarith [Real.exp_one_lt_d9]
    have e2 := tiny_ge ha (not_le.mp c).le
    have e3 : dec a N * 1 ≤ tiny a N := by nlinarith [not_le.mp c]
    calc _ ≤ 38400 / K * dec a N * (Real.exp (N * (Real.exp 1 - 1)) * Real.exp (-(2*N))) := by
          gcongr; exact h1 1
      _ ≤ 38400 / K * dec a N * 1 := by gcongr
      _ = 38400 / K * (dec a N * 1) := by ring
      _ ≤ _ := by gcongr; norm_num

theorem many_mean (hs : MeasurableSet s) (hK : 1000 ≤ K) (ha : 0 ≤ a) {N : ℝ} (hN : K ≤ 2 * N)
    (hNe : N = m * P.real s) :
    Integrable (fun Y => many K a N (num s Y)) (Measure.pi fun _ : Fin m => P) ∧
    ∫ Y : Fin m → ℝ, many K a N (num s Y) ∂Measure.pi (fun _ => P) ≤
      1000000 / K * tiny a N := by
  have hN0 : 0 < N := by linarith
  have hd := dec_pos ha hN0.le
  have h1 := num_exp (P := P) (m := m) hs (-1)
  simp only [← hNe] at h1
  unfold many
  refine ⟨(num_exp_int hs _).const_mul _, ?_⟩
  rw [integral_const_mul]
  have e1 : Real.exp (26/100 * N) * Real.exp (N * (Real.exp (-1) - 1)) ≤ Real.exp (-(N/3)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [Real.exp_neg_one_lt_d9]
  have e2 : N ^ 5 * Real.exp (-(N/3)) ≤ 29160 := by
    have := Real.pow_div_factorial_le_exp (N/3) (by positivity) 5
    rw [div_le_iff₀ (by positivity)] at this
    norm_num [Nat.factorial] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have e : (N/3) ^ 5 = N ^ 5 / 243 := by ring
    rw [e] at this; linarith
  calc _ ≤ 25/2 * N ^ 5 * dec a N * Real.exp (26/100*N) * Real.exp (N * (Real.exp (-1) - 1)) := by
        gcongr
    _ = 25/2 * N ^ 5 * dec a N * (Real.exp (26/100*N) * Real.exp (N * (Real.exp (-1) - 1))) := by
        ring
    _ ≤ 25/2 * N ^ 5 * dec a N * Real.exp (-(N/3)) := by gcongr
    _ = 25/2 * (N ^ 5 * Real.exp (-(N/3))) * dec a N := by ring
    _ ≤ 25/2 * 29160 * dec a N := by gcongr
    _ ≤ 729000 / K * (N * dec a N) := by
        rw [show 729000 / K * (N * dec a N) = 729000 / K * N * dec a N by ring]
        refine mul_le_mul_of_nonneg_right ?_ hd.le
        rw [div_mul_eq_mul_div 729000, le_div_iff₀ (by linarith)]
        linarith
    _ ≤ _ := by
        have := tiny_ge ha (N := N) (by linarith)
        gcongr; norm_num

theorem far_mean (h : On s φ) (hφ : Measurable φ) (hs : MeasurableSet s) (hK : 20000 ≤ K)
    (ha : 0 ≤ a) {N κ : ℝ} (hκ : κ = K * (1 + Real.log (1 + a * N))) (hN : κ ≤ 80 * N)
    (hN0 : 0 < N) (hNe : N = m * P.real s) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Integrable (fun Y => far κ N (σ * dif P φ Y)) (Measure.pi fun _ : Fin m => P) ∧
    ∫ Y : Fin m → ℝ, far κ N (σ * dif P φ Y) ∂Measure.pi (fun _ => P) ≤
      125000 / K * tiny a N := by
  have hl := log_nonneg' ha hN0.le
  have hKκ : K ≤ κ := by rw [hκ]; nlinarith
  have hκ0 : 0 < κ := by linarith
  have hl2 : lam κ N ^ 2 = κ / N / 62500 := by
    rw [lam, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hlb : |2 * lam κ N * σ| ≤ 1/4 := by
    have e1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have e2 : 0 ≤ lam κ N := by unfold lam; positivity
    have e3 : κ / N ≤ 80 := (div_le_iff₀ hN0).mpr hN
    have e4 : lam κ N ≤ 1/8 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      rw [hl2]; linarith
    rw [abs_mul, e1, mul_one, abs_of_nonneg (by positivity)]; linarith
  have h1 := h.dif_exp (P := P) (m := m) hφ hs hlb
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have e0 : 4 * (2 * lam κ N * σ) ^ 2 * (m * P.real s) = 16 / 62500 * κ := by
    rw [← hNe, mul_pow, mul_pow, hl2, hσ2]; field_simp; norm_num
  rw [e0] at h1
  have e1 : ∀ Y : Fin m → ℝ, 2 * lam κ N * (σ * dif P φ Y) = 2 * lam κ N * σ * dif P φ Y :=
    fun Y => by ring
  simp only [far, e1]
  refine ⟨(h.dif_exp_int hφ _).const_mul _, ?_⟩
  rw [integral_const_mul]
  have e2 : Real.exp (-(κ/2000)) * Real.exp (16/62500 * κ) ≤ dec a N := by
    have h0 : 0 < 1 + a * N := by positivity
    have e3 : dec a N = Real.exp (-3 * Real.log (1 + a * N)) := by
      have := Real.exp_mul (Real.log (1 + a*N)) (-3)
      rw [mul_comm, this, Real.exp_log h0, dec]
      exact_mod_cast (Real.rpow_intCast (1 + a * N) (-3)).symm
    rw [e3, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : 20000 * (1 + Real.log (1 + a * N)) ≤ κ := by rw [hκ]; gcongr
    linarith
  calc _ ≤ 125000 * N / κ * Real.exp (-(κ/2000)) * Real.exp (16/62500 * κ) := by gcongr
    _ = 125000 * N / κ * (Real.exp (-(κ/2000)) * Real.exp (16/62500 * κ)) := by ring
    _ ≤ 125000 * N / K * dec a N := by gcongr
    _ = 125000 / K * (N * dec a N) := by ring
    _ ≤ _ := by
        have := tiny_ge ha (N := N) (by linarith)
        gcongr

/-- The error of the step on s. -/
def stepErr (P : Measure ℝ) (K a : ℝ) (s : Set ℝ) (φ φ' : ℝ → ℝ) (Y : Fin m → ℝ) : ℝ :=
  err K a (num s Y) (tot φ Y) (tot φ' Y) (m * ∫ x, φ x ∂P) (m * ∫ x, φ' x ∂P)

omit [IsProbabilityMeasure P] in
theorem stepErr_meas (hφ : Measurable φ) (hφ' : Measurable φ') (hs : MeasurableSet s) :
    Measurable (stepErr (m := m) P K a s φ φ') := by
  have h1 := tot_meas (m := m) hφ
  have h2 := tot_meas (m := m) hφ'
  have h3 := num_meas (m := m) hs
  unfold stepErr err pr
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

omit [IsProbabilityMeasure P] in
theorem stepErr_le (Y : Fin m → ℝ) : stepErr P K a s φ φ' Y ≤
    dif P φ Y ^ 2 + dif P φ' Y ^ 2 + ((m * ∫ x, φ x ∂P) ^ 2 + (m * ∫ x, φ' x ∂P) ^ 2) := by
  unfold stepErr err dif
  split_ifs <;> nlinarith [sq_nonneg (m * ∫ x, φ x ∂P), sq_nonneg (m * ∫ x, φ' x ∂P),
    sq_nonneg (tot φ Y - m * ∫ x, φ x ∂P), sq_nonneg (tot φ' Y - m * ∫ x, φ' x ∂P)]

theorem stepErr_int (h : On s φ) (hφ : Measurable φ) (h' : On s φ') (hφ' : Measurable φ')
    (hs : MeasurableSet s) :
    Integrable (stepErr P K a s φ φ') (Measure.pi fun _ : Fin m => P) :=
  (((h.dif_sq_int hφ).add (h'.dif_sq_int hφ')).add (integrable_const _)).mono'
    (stepErr_meas hφ hφ' hs).aestronglyMeasurable (ae_of_all _ fun Y => by
      rw [Real.norm_of_nonneg (by unfold stepErr; exact err_nonneg)]; exact stepErr_le Y)

end OracleCount.SquareRisk.Pilot
