import ShortBins.Equal
import CountCurve.Exists
import Mathlib.Tactic

/-! # The hypotheses hold together for f = 1/2 + x and w = (n+1)^(-3/2) -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

theorem width_example : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/20:ℝ) ≤ n^2*((n:ℝ)+1)^(-(3/2):ℝ) ∧
    n^2*((n:ℝ)+1)^(-(3/2):ℝ) ≤ (n:ℝ)^(3/5-1/20:ℝ) := by
  have h1 := (tendsto_rpow_atTop (show (0:ℝ) < 9/20 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, h1.eventually_ge_atTop ((2:ℝ)^(3/2:ℝ))] with n hn h2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have e1 : (n:ℝ)^2*(n:ℝ)^(-(3/2):ℝ) = (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn']; norm_num
  constructor
  · have h3 : (2*(n:ℝ))^(-(3/2):ℝ) ≤ ((n:ℝ)+1)^(-(3/2):ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hn'.le] at h3
    simp only [Function.comp] at h2
    have e2 : (n:ℝ)^(1/2:ℝ) = (n:ℝ)^(1/20:ℝ)*(n:ℝ)^(9/20:ℝ) := by rw [← Real.rpow_add hn']; norm_num
    have e3 : (2:ℝ)^(-(3/2):ℝ)*(2:ℝ)^(3/2:ℝ) = 1 := by rw [← Real.rpow_add (by norm_num)]; norm_num
    calc (n:ℝ)^(1/20:ℝ) = (n:ℝ)^(1/20:ℝ)*((2:ℝ)^(-(3/2):ℝ)*(2:ℝ)^(3/2:ℝ)) := by rw [e3, mul_one]
      _ ≤ (n:ℝ)^(1/20:ℝ)*((2:ℝ)^(-(3/2):ℝ)*(n:ℝ)^(9/20:ℝ)) := by gcongr
      _ = (n:ℝ)^2*((2:ℝ)^(-(3/2):ℝ)*(n:ℝ)^(-(3/2):ℝ)) := by
          rw [mul_left_comm ((n:ℝ)^2), e1, e2]; ring
      _ ≤ _ := by gcongr
  · calc _ ≤ (n:ℝ)^2*(n:ℝ)^(-(3/2):ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos hn' (by linarith) (by norm_num)
      _ ≤ _ := by rw [e1]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

/-- **An example.** For f = 1/2 + x and w = (n+1)^(-3/2) there are fits within 1/(n+1) of the best
and a perfect choice, and all conclusions hold. -/
theorem linear_short : ∃ (c : ∀ n : ℕ, ∀ k : Numbers (((n:ℝ)+1)^(-(3/2):ℝ)), (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (K : ∀ n : ℕ, (Fin n → ℝ) → Numbers (((n:ℝ)+1)^(-(3/2):ℝ))),
    (∀ n : ℕ, Fits (((n:ℝ)+1)^(-(3/2):ℝ)) (1/((n:ℝ)+1)) (c n)) ∧
    (∀ n, PerfectChoice (fun x => 1/2 + x) (c n) (K n)) ∧
    Tendsto (fun n : ℕ => (∫ X, listLoss (fun x => 1/2 + x) (c n) (K n X) X ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)^2*((n:ℝ)+1)^(-(3/2):ℝ))^(2/3:ℝ)*
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 (1/3^(1/3:ℝ))) ∧
    Tendsto (fun n : ℕ => (∫ X, histLoss (fun x => 1/2 + x) X (cutBins (evenCuts ⌊(n:ℝ)^(1/3:ℝ)⌋₊))
        ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 0) := by
  have h0 (n : ℕ) : (0:ℝ) < n+1 := by positivity
  choose c K hc hK using fun n : ℕ => exists_perfect (fun x => 1/2 + x) n
    (w := ((n:ℝ)+1)^(-(3/2):ℝ)) (Real.rpow_pos_of_pos (h0 n) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
    (τ := 1/((n:ℝ)+1)) (by positivity)
  have hr : InRange (1/20) fun n : ℕ => ((n:ℝ)+1)^(-(3/2):ℝ) := ⟨by norm_num, width_example⟩
  have hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < 1/2 + x := fun x hx => by linarith [hx.1]
  have hτ : Tendsto (fun n : ℕ => ((n:ℝ)^2*((n:ℝ)+1)^(-(3/2):ℝ))^(2/3:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (hr.power (a := 2/3) (b := 1) (by norm_num) (by norm_num))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ hn' (by linarith)
  obtain ⟨h1, _, h3⟩ := perfect_short linear_example.1 hpos linear_example.2 hr.pos hr.mem hτ hc hK
  have h4 := equal_beat linear_example.1 hpos linear_example.2 hr.pos hr.mem hτ hc
  have e : (∫ x in (0:ℝ)..1, |deriv (fun x : ℝ => 1/2 + x) x|^(2/3:ℝ)) = 1 := by simp
  rw [e] at h3
  exact ⟨c, K, hc, hK, h1, h3, h4⟩

end OracleCount.ShortBins
