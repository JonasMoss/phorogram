module

public import SquareRisk.Pilot.Sum

/-! # The rate of the lines for a fixed threshold

`lines_rate`: m^(2/3) times the mean error of `lines k` is at most C/k + ε for all large m. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
open JumpRisk GeneralPilot
variable {f : ℝ → ℝ} {m k : ℕ}

theorem root_le (hm : 0 < m) : (m:ℝ) ^ (1/3:ℝ) ≤ m := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  simpa using Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1/3:ℝ) ≤ 1)

theorem start_pow (k m : ℕ) : (2:ℝ) ^ start k m ≤ 1 + (m:ℝ) ^ (1/3:ℝ) / k := by
  have h0 : 0 ≤ (m:ℝ) ^ (1/3:ℝ) / k := by positivity
  unfold start
  by_cases h : ⌊(m:ℝ) ^ (1/3:ℝ) / k⌋₊ = 0
  · rw [h]; simpa using h0
  · have h1 : (2:ℝ) ^ Nat.log 2 ⌊(m:ℝ) ^ (1/3:ℝ) / k⌋₊ ≤ ⌊(m:ℝ) ^ (1/3:ℝ) / k⌋₊ := by
      exact_mod_cast Nat.pow_log_le_self 2 h
    linarith [Nat.floor_le h0]

theorem start_le (hm : 0 < m) (hk : 1 ≤ k) : start k m ≤ depth m := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ⌊(m:ℝ) ^ (1/3:ℝ) / k⌋₊ ≤ m := by
    refine Nat.floor_le_of_le ((div_le_self (by positivity) hk').trans (root_le hm))
  have := Nat.log_mono_right (b := 2) h1
  unfold start depth; omega

theorem depth_small (hm : 0 < m) :
    2 * ((m:ℝ) ^ (1/3:ℝ) * (m * (1/2) ^ depth m)) ≤ 1 := by
  have h1 : (m:ℝ) ≤ 2 ^ (Nat.log 2 m + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two m).le
  have h2 : (1/2:ℝ) ^ depth m = 1 / (2 * (2 ^ (Nat.log 2 m + 1)) ^ 2) := by
    rw [depth, one_div_pow, pow_succ, mul_comm 2 (Nat.log 2 m + 1), pow_mul]; ring
  have h3 := root_le hm
  have h0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rw [h2]
  set A : ℝ := 2 ^ (Nat.log 2 m + 1)
  have hA : 0 < A := by positivity
  have e : 2 * ((m:ℝ) ^ (1/3:ℝ) * (m * (1 / (2 * A ^ 2)))) = (m:ℝ) ^ (1/3:ℝ) * m / A ^ 2 := by
    field_simp
  rw [e, div_le_one (by positivity), pow_two]
  exact mul_le_mul (h3.trans h1) h1 h0 hA.le

theorem root_neg : Tendsto (fun m : ℕ => (m:ℝ) ^ (-(1/3):ℝ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

/-- **The rate for a fixed threshold.** -/
theorem lines_rate (h : QDens f) (hc : Cheap f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 20000 ≤ k → ∀ ε, 0 < ε →
    ∀ᶠ m : ℕ in atTop, (m:ℝ) ^ (2/3:ℝ) *
      ∫ Y : Fin m → ℝ, sqDist (lines k Y) f ∂Measure.pi (fun _ => densLaw f) ≤ C / k + ε := by
  obtain ⟨C₀, hC, hF⟩ := hc.false
  refine ⟨8 + 3000000 * C₀.toReal, by positivity, fun k hk ε hε => ?_⟩
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hS := (hc.steps k hk0).eventually (ge_mem_nhds
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 2400)))
  have hr := (root_neg.const_mul 21).eventually (ge_mem_nhds
    (by rw [mul_zero]; positivity : 21 * 0 < ε / 4))
  have ht := ((tl_small h hc).const_mul 2).eventually (ge_mem_nhds
    (by rw [mul_zero]; positivity : 2 * 0 < ε / 4))
  filter_upwards [hS, hr, ht, eventually_gt_atTop 0] with m a1 a2 a3 hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have b1 := tr_cheap (G := (m:ℝ) ^ (1/3:ℝ)) h hm hk0 (by positivity) (start_le hm hk0)
    (depth_small hm)
  have e0 : (m:ℝ)^(2/3:ℝ) = (m:ℝ)^(-(1/3):ℝ) * m := by
    rw [← Real.rpow_add_one hm'.ne']; norm_num
  have e1 : (m:ℝ)^(-(1/3):ℝ) * (m:ℝ)^(1/3:ℝ) = 1 := by
    rw [← Real.rpow_add hm']; norm_num
  have hr0 : 0 < (m:ℝ)^(-(1/3):ℝ) := by positivity
  have b2 : 8 * (m:ℝ)^(-(1/3):ℝ) * 2^start k m ≤ 8 * (m:ℝ)^(-(1/3):ℝ) + 8 / k := by
    calc _ ≤ 8 * (m:ℝ)^(-(1/3):ℝ) * (1 + (m:ℝ) ^ (1/3:ℝ) / k) := by
          gcongr; exact start_pow k m
      _ = 8 * (m:ℝ)^(-(1/3):ℝ) + 8 / k * ((m:ℝ)^(-(1/3):ℝ) * (m:ℝ)^(1/3:ℝ)) := by ring
      _ = _ := by rw [e1, mul_one]
  have b3 : (m:ℝ)^(2/3:ℝ) * tr (bd f k m) (rss f) (depth m) 0 1 ≤
      8 * (m:ℝ)^(-(1/3):ℝ) + 8 / k + 600 * (ε / 2400) + 3000000 / k * C₀.toReal + ε / 4 := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (b1.trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 600) (by norm_num),
      ENNReal.ofReal_mul (p := 3000000 / (k:ℝ)) (by positivity), ENNReal.ofReal_toReal hC,
      show ENNReal.ofReal 600 = 600 by norm_num]
    gcongr
    exact hF m hm
  have b4 := mul_le_mul_of_nonneg_left (lines_risk h hm hk).2
    (by positivity : 0 ≤ (m:ℝ)^(2/3:ℝ))
  have b5 : (m:ℝ)^(2/3:ℝ) * (13 / m) = 13 * (m:ℝ)^(-(1/3):ℝ) := by rw [e0]; field_simp
  rw [mul_add, b5] at b4
  have e2 : (8 + 3000000 * C₀.toReal) / k = 8 / k + 3000000 / k * C₀.toReal := by ring
  rw [e2]
  linarith

end OracleCount.SquareRisk.Pilot
