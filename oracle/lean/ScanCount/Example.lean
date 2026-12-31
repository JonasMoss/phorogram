import ScanCount.Main
import Mathlib.Tactic

/-! # The hypotheses hold together for f = 1/2 + x and w = (n+1)^(-1/2) -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk BinNumber CountCurve FrequencyRule

theorem half_bounds {n : ℕ} (hn : 0 < n) : (n:ℝ)^(-(1/2):ℝ)/2 ≤ ((n:ℝ)+1)^(-(1/2):ℝ) ∧
    ((n:ℝ)+1)^(-(1/2):ℝ) ≤ (n:ℝ)^(-(1/2):ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, Real.rpow_le_rpow_of_nonpos hn' (by linarith) (by norm_num)⟩
  have h1 : (4*(n:ℝ))^(-(1/2):ℝ) ≤ ((n:ℝ)+1)^(-(1/2):ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : (4:ℝ)^(-(1/2):ℝ) = 1/2 := by
    rw [show (4:ℝ) = 2^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]
  rw [Real.mul_rpow (by norm_num) hn'.le, h2] at h1
  linarith

/-- The limits needed of w = (n+1)^(-1/2) and τ = 1/(n+1). -/
theorem half_widths : Tendsto (fun n : ℕ => ((n:ℝ)+1)^(-(1/2):ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*((n:ℝ)+1)^(-(1/2):ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => n*((n:ℝ)+1)^(-(1/2):ℝ)/Real.log n) atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => n*((n:ℝ)+1)^(-(1/2):ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
  have h0 (n : ℕ) : (0:ℝ) < n+1 := by positivity
  have hw (n : ℕ) : 0 < ((n:ℝ)+1)^(-(1/2):ℝ) := Real.rpow_pos_of_pos (h0 n) _
  have hτ (n : ℕ) : 0 ≤ 1/((n:ℝ)+1) := by positivity
  have pw {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ => (n:ℝ)^(-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have hw0 : Tendsto (fun n : ℕ => ((n:ℝ)+1)^(-(1/2):ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => (hw n).le) ?_ (pw (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [eventually_gt_atTop 0] with n hn using (half_bounds hn).2
  have hw1 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*((n:ℝ)+1)^(-(1/2):ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (hw n).le) ?_
      (pw (show (0:ℝ) < 1/6 by norm_num))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    calc _ ≤ (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(-(1/2):ℝ) :=
          mul_le_mul_of_nonneg_left (half_bounds hn).2 (by positivity)
      _ = _ := by rw [← Real.rpow_add hn']; norm_num
  have hd : Tendsto (fun n : ℕ => n*((n:ℝ)+1)^(-(1/2):ℝ)/Real.log n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (half_dense.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hl.le
    have := mul_le_mul_of_nonneg_left (half_bounds (by omega : 0 < n)).1 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hτ1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ (pw (show (0:ℝ) < 1/3 by norm_num))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    calc _ ≤ (n:ℝ)^(2/3:ℝ)*(n:ℝ)^(-1:ℝ) := by
          rw [Real.rpow_neg_one, one_div]; gcongr; linarith
      _ = _ := by rw [← Real.rpow_add hn']; norm_num
  have hτ2 : Tendsto (fun n : ℕ => n*((n:ℝ)+1)^(-(1/2):ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw n).le) (hτ n)) (fun n => ?_) hw0
    have h1 : (n:ℝ)*(1/((n:ℝ)+1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (h0 n)]; linarith
    calc _ = ((n:ℝ)+1)^(-(1/2):ℝ)*((n:ℝ)*(1/((n:ℝ)+1))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (hw n).le h1
  exact ⟨hw0, hw1, hd, hτ1, hτ2⟩

/-- **An example.** For f = 1/2 + x and w = (n+1)^(-1/2) there are fits within 1/(n+1) of the best and
a perfect choice, and the conclusions of `perfect_dense` and `equal_dense` hold. -/
theorem linear_dense : ∃ (c : ∀ n : ℕ, ∀ k : Numbers (((n:ℝ)+1)^(-(1/2):ℝ)), (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (K : ∀ n : ℕ, (Fin n → ℝ) → Numbers (((n:ℝ)+1)^(-(1/2):ℝ))),
    (∀ n : ℕ, Fits (((n:ℝ)+1)^(-(1/2):ℝ)) (1/((n:ℝ)+1)) (c n)) ∧
    (∀ n, PerfectChoice (fun x => 1/2 + x) (c n) (K n)) ∧
    Tendsto (fun n : ℕ => (∫ X, listLoss (fun x => 1/2 + x) (c n) (K n X) X ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (∫ X, histLoss (fun x => 1/2 + x) X (cutBins (evenCuts ⌊(n:ℝ)^(1/3:ℝ)⌋₊))
        ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 0) := by
  have h0 (n : ℕ) : (0:ℝ) < n+1 := by positivity
  have hw (n : ℕ) : 0 < ((n:ℝ)+1)^(-(1/2):ℝ) := Real.rpow_pos_of_pos (h0 n) _
  choose c K hc hK using fun n : ℕ => exists_perfect (fun x => 1/2 + x) n (hw n)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
    (τ := 1/((n:ℝ)+1)) (by positivity)
  have hτ (n : ℕ) : 0 ≤ 1/((n:ℝ)+1) := by positivity
  obtain ⟨hw0, hw1, hd, hτ1, hτ2⟩ := half_widths
  have h1 := perfect_dense linear_density.1 linear_density.2 hw hw0 hd hτ hτ1 hτ2 hc hK
  obtain ⟨_, h2, h3⟩ := equal_dense linear_density.1 linear_density.2 hw hw1 hd hτ hτ1 hc
  exact ⟨c, K, hc, hK, h1, h2, h3⟩

end OracleCount.ScanCount
