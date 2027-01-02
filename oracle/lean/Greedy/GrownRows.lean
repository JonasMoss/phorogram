import Greedy.GrownOnly

/-!
# Expected loss without a floor

The bounds of `no_floor` and `real_no_floor` for the expected loss, in the form of Theorem 3 of
oracle/entries/fitted-trees.md.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised

variable {f : ℝ → ℝ}

/-- Expected loss in Theorem 2, part 3, for all prunings at once. -/
theorem no_floor_risk (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (w : ℕ → ℝ) (k : ℕ → ℕ), (∀ n, 1 ≤ k n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * max (w n) (k n/n)) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, RiskGe f n
        (c * Real.log (Real.log (freedom n (max (w n) (k n/n)))) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ))
        fun _ => PrunedCart (floorRule (w n) (k n)) := by
  obtain ⟨c, hc, H⟩ := low_floor hf hne
  obtain ⟨M₀, N, H⟩ := H (1/2) (by norm_num)
  refine ⟨c/2, by positivity, fun w k hk h0 => ?_⟩
  have hM : ∀ᶠ n : ℕ in atTop, max M₀ (Real.exp 1) ≤ freedom n (max (w n) (k n/n)) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    set b := max M₀ (Real.exp 1)
    have hb : 0 < b := lt_max_of_lt_right (Real.exp_pos 1)
    filter_upwards [h1.eventually_ge_atTop b, h0.eventually_lt_const (one_div_pos.mpr hb),
      eventually_gt_atTop 0] with n a1 a2 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have a3 : 0 < max (w n) ((k n:ℝ)/n) :=
      lt_max_of_lt_right (div_pos (by exact_mod_cast hk n) hn')
    refine le_min a1 ?_
    rw [le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ hb] at a2
    linarith
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N, hM] with n hn hN hM
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have a3 : 0 < max (w n) ((k n:ℝ)/n) :=
    lt_max_of_lt_right (div_pos (by exact_mod_cast hk n) hn')
  obtain ⟨m1, m2⟩ := max_le_iff.mp hM
  have hl : 0 ≤ Real.log (Real.log (freedom n (max (w n) (k n/n)))) :=
    Real.log_nonneg ((Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le m2)).mpr m2)
  have := ((H n hN _ m1 (min_le_left _ _)).mono (Q' := fun _ => PrunedCart (floorRule (w n) (k n)))
    fun X l P r h => ⟨_, .inl ⟨w n, k n, freedom_mul hn a3, rfl⟩, h⟩).risk hf.h1 (by positivity)
  refine cast (congrArg (fun R => RiskGe f n R _) ?_) this
  ring

/-- **Theorem 3, lower bounds.** Allow cuts at every real number, with least width w > 0. If w is
at least n^(-2/3) and of smaller order than n^(-1/3), the expected loss of all prunings is at least
of order n^(-2/3) (log log (n^(-1/3)/w))^(2/3). If w is below n^(-2/3), it is at least of order
n^(-2/3) (log log n)^(2/3). -/
theorem real_no_floor_risk (hf : SmoothDensity f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ f 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℕ → ℝ, (∀ n, 0 < w n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 0) → ∀ᶠ n : ℕ in atTop,
        ((n:ℝ)^(-(2/3):ℝ) ≤ w n → RiskGe f n
          (c * Real.log (Real.log ((n:ℝ)^(-(1/3):ℝ) / w n)) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ))
          fun _ => PrunedCart (realRule (w n))) ∧
        (w n < (n:ℝ)^(-(2/3):ℝ) → RiskGe f n
          (c * Real.log (Real.log n) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ))
          fun _ => PrunedCart (realRule (w n))) := by
  obtain ⟨c, hc, H⟩ := low_floor hf hne
  obtain ⟨M₀, N, H⟩ := H (1/2) (by norm_num)
  refine ⟨c/4, by positivity, fun w hw h0 => ?_⟩
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop N,
    (freedom_top hw h0).eventually_ge_atTop (max M₀ (Real.exp 1)),
    hll.eventually_ge_atTop (2*Real.log 3)] with n hn hN hM hL
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨m1, m2⟩ := max_le_iff.mp hM
  have hl : 0 ≤ Real.log (Real.log (freedom n (w n))) :=
    Real.log_nonneg ((Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le m2)).mpr m2)
  obtain ⟨B, b1, b2, b3⟩ := ((H n hN _ m1 (min_le_left _ _)).mono
    (Q' := fun _ => PrunedCart (realRule (w n))) fun X l P r h =>
      ⟨_, .inr ⟨w n, freedom_mul (by omega) (hw n), rfl⟩, h⟩).risk hf.h1 (by positivity)
  have hr0 : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have hwn := hw n
  have e1 : (n:ℝ)^(-(2/3):ℝ) * (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) = 1 := by
    rw [← Real.rpow_add hn', ← Real.rpow_add hn']; norm_num
  constructor
  · intro h
    have e : freedom n (w n) = (n:ℝ)^(-(1/3):ℝ) / w n := by
      have e2 : 1/((n:ℝ)^(1/3:ℝ) * w n) = (n:ℝ)^(-(1/3):ℝ) / w n := by
        rw [Real.rpow_neg hn'.le]; field_simp
      rw [freedom, ← e2, min_eq_right]
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hr0.le) hr0.le
      linarith
    rw [e] at b2 hl
    refine ⟨B, b1, le_trans ?_ b2, b3⟩
    have : 0 ≤ c * Real.log (Real.log ((n:ℝ)^(-(1/3):ℝ) / w n)) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ) := by
      positivity
    linarith
  · intro h
    have e : freedom n (w n) = (n:ℝ)^(1/3:ℝ) := by
      rw [freedom, min_eq_left]
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.le hr0.le) hr0.le
      linarith
    rw [e] at b2
    refine ⟨B, b1, le_trans ?_ b2, b3⟩
    have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
    have e3 : Real.log (Real.log ((n:ℝ)^(1/3:ℝ))) = Real.log (Real.log n) - Real.log 3 := by
      rw [Real.log_rpow hn', Real.log_mul (by norm_num) hlog.ne', one_div, Real.log_inv]; ring
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    set L := Real.log (Real.log (n:ℝ))
    have h5 : 0 ≤ (L - Real.log 3)^(2/3:ℝ) := Real.rpow_nonneg (by linarith) _
    have h4 : L^(2/3:ℝ) ≤ 2 * (L - Real.log 3)^(2/3:ℝ) := by
      calc L^(2/3:ℝ) ≤ (2*(L - Real.log 3))^(2/3:ℝ) := by gcongr <;> linarith
        _ = 2^(2/3:ℝ) * (L - Real.log 3)^(2/3:ℝ) :=
          Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 2^(1:ℝ) * (L - Real.log 3)^(2/3:ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by norm_num)) h5
        _ = _ := by rw [Real.rpow_one]
    rw [e3]
    calc c/4 * L^(2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ)
        ≤ c/4 * (2 * (L - Real.log 3)^(2/3:ℝ)) * (n:ℝ)^(-(2/3):ℝ) := by gcongr
      _ = _ := by ring

end GrownTree
