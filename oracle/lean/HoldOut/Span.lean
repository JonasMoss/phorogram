import HoldOut.Merge
import Mathlib.Tactic

/-! # Two close sample sizes stay in the range n^κ ≤ n² w ≤ n^(3/5-κ)

The limits here are used to put two sample sizes with one width into one sequence. -/

open Set Filter Topology
noncomputable section
namespace OracleCount.HoldOut

/-- Widths used at all other sample sizes. -/
def spare (m : ℕ) : ℝ := (max (m:ℝ) 1)^(-(17/10):ℝ)

theorem spare_pos (m : ℕ) : 0 < spare m := Real.rpow_pos_of_pos (by positivity) _
theorem spare_le (m : ℕ) : spare m ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by norm_num)

theorem spare_eq : ∀ᶠ m : ℕ in atTop, (m:ℝ)^2*spare m = (m:ℝ)^(3/10:ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  simp only [spare]
  rw [max_eq_left hm1, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; norm_num

theorem pow_top {e : ℝ} (he : 0 < e) : Tendsto (fun n : ℕ => (n:ℝ)^e) atTop atTop :=
  (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop

theorem pow_zero_lim {e : ℝ} (he : 0 < e) : Tendsto (fun n : ℕ => (n:ℝ)^(-e)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop

theorem spare_low {κ : ℝ} (hκ' : κ ≤ 3/10) (hκ : 0 < κ) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*spare m/(m:ℝ)^(κ/2)) atTop atTop := by
  refine (pow_top (show 0 < 3/10-κ/2 by linarith)).congr' ?_
  filter_upwards [spare_eq, eventually_gt_atTop 0] with m h1 h2
  have h4 : (0:ℝ) < m := by exact_mod_cast h2
  rw [h1, Real.rpow_sub h4]

theorem spare_high {κ : ℝ} (hκ' : κ ≤ 3/10) (hκ : 0 < κ) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*spare m/(m:ℝ)^(3/5-κ/2)) atTop (𝓝 0) := by
  refine (pow_zero_lim (show 0 < 3/10-κ/2 by linarith)).congr' ?_
  filter_upwards [spare_eq, eventually_gt_atTop 0] with m h1 h2
  have h4 : (0:ℝ) < m := by exact_mod_cast h2
  rw [h1, ← Real.rpow_sub h4]; congr 1; ring

theorem spare_tol : Tendsto (fun m : ℕ => ((m:ℝ)^2*spare m)^(2/3:ℝ)*(1/((m:ℝ)+1))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun m => mul_nonneg (Real.rpow_nonneg
    (mul_nonneg (sq_nonneg _) (spare_pos _).le) _) (by positivity)) ?_ (pow_zero_lim (show (0:ℝ) < 4/5 by norm_num))
  filter_upwards [spare_eq, eventually_gt_atTop 0] with m h1 h2
  have h4 : (0:ℝ) < m := by exact_mod_cast h2
  rw [h1, ← Real.rpow_mul h4.le]
  calc _ ≤ (m:ℝ)^(3/10*(2/3):ℝ)*(m:ℝ)^(-1:ℝ) := by
        rw [Real.rpow_neg_one, one_div]; gcongr; linarith
    _ = _ := by rw [← Real.rpow_add h4]; norm_num

variable {κ : ℝ} {N B : ℕ → ℕ} {x : ℕ → ℝ} (tN : Tendsto N atTop atTop) (hκ : 0 < κ) (hx : ∀ i, 0 < x i)
  (hrN : ∀ᶠ i in atTop, (N i:ℝ)^κ ≤ (N i:ℝ)^2*x i ∧ (N i:ℝ)^2*x i ≤ (N i:ℝ)^(3/5-κ))

include tN hκ hrN in
theorem first_low : Tendsto (fun i => (N i:ℝ)^2*x i/(N i:ℝ)^(κ/2)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((pow_top (half_pos hκ)).comp tN)
  filter_upwards [hrN, tN.eventually_gt_atTop 0] with i h1 h2
  have h4 : (0:ℝ) < N i := by exact_mod_cast h2
  simp only [Function.comp]
  rw [le_div_iff₀ (by positivity), ← Real.rpow_add h4, add_halves]; exact h1.1

include tN hκ hrN hx in
theorem first_high : Tendsto (fun i => (N i:ℝ)^2*x i/(N i:ℝ)^(3/5-κ/2)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg (mul_nonneg (sq_nonneg _) (hx _).le)
    (by positivity)) ?_ ((pow_zero_lim (half_pos hκ)).comp tN)
  filter_upwards [hrN, tN.eventually_gt_atTop 0] with i h1 h2
  have h4 : (0:ℝ) < N i := by exact_mod_cast h2
  simp only [Function.comp]
  rw [div_le_iff₀ (by positivity), ← Real.rpow_add h4]
  exact h1.2.trans_eq (by congr 1; ring)

variable (half : ∀ᶠ i in atTop, 0 < (B i:ℝ) ∧ (N i:ℝ)/2 ≤ B i ∧ (B i:ℝ) ≤ N i)

include tN hκ hrN hx half in
theorem second_low : Tendsto (fun i => (B i:ℝ)^2*x i/(B i:ℝ)^(κ/2)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (((pow_top (half_pos hκ)).comp tN).atTop_div_const (show (0:ℝ) < 4 by norm_num))
  filter_upwards [hrN, half] with i h1 ⟨h2, h3, h5⟩
  have h4 : (0:ℝ) < N i := h2.trans_le h5
  have h6 := hx i
  simp only [Function.comp]
  rw [le_div_iff₀ (by positivity)]
  calc (N i:ℝ)^(κ/2)/4*(B i:ℝ)^(κ/2) ≤ (N i:ℝ)^(κ/2)/4*(N i:ℝ)^(κ/2) := by gcongr
    _ = (N i:ℝ)^κ/4 := by rw [div_mul_eq_mul_div, ← Real.rpow_add h4, add_halves]
    _ ≤ ((N i:ℝ)^2*x i)/4 := div_le_div_of_nonneg_right h1.1 (by norm_num)
    _ = ((N i:ℝ)/2)^2*x i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2) h6.le

include tN hκ hrN hx half in
theorem second_high (hκ' : κ ≤ 3/10) : Tendsto (fun i => (B i:ℝ)^2*x i/(B i:ℝ)^(3/5-κ/2)) atTop (𝓝 0) := by
  have h0 := ((pow_zero_lim (half_pos hκ)).comp tN).const_mul (2:ℝ)
  rw [mul_zero] at h0
  refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg (mul_nonneg (sq_nonneg _) (hx _).le)
    (by positivity)) ?_ h0
  filter_upwards [hrN, half] with i h1 ⟨h2, h3, h5⟩
  have h4 : (0:ℝ) < N i := h2.trans_le h5
  have h6 := hx i
  have h7 : (N i:ℝ)^(3/5-κ/2) ≤ 2*(B i:ℝ)^(3/5-κ/2) := by
    calc _ ≤ (2*(B i:ℝ))^(3/5-κ/2) := Real.rpow_le_rpow h4.le (by linarith) (by linarith)
      _ = 2^(3/5-κ/2)*(B i:ℝ)^(3/5-κ/2) := Real.mul_rpow (by norm_num) h2.le
      _ ≤ 2^(1:ℝ)*(B i:ℝ)^(3/5-κ/2) := by
        gcongr
        · norm_num
        · linarith
      _ = _ := by rw [Real.rpow_one]
  simp only [Function.comp]
  rw [div_le_iff₀ (by positivity)]
  calc (B i:ℝ)^2*x i ≤ (N i:ℝ)^2*x i := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2.le h5 2) h6.le
    _ ≤ (N i:ℝ)^(3/5-κ) := h1.2
    _ = (N i:ℝ)^(-(κ/2))*(N i:ℝ)^(3/5-κ/2) := by rw [← Real.rpow_add h4]; congr 1; ring
    _ ≤ (N i:ℝ)^(-(κ/2))*(2*(B i:ℝ)^(3/5-κ/2)) := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

end OracleCount.HoldOut
