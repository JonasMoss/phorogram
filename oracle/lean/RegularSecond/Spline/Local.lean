module

public import RegularSecond.Spline.Exception
public import RegularSecond.Gap.Interface
public import RegularSecond.Noise.Main

/-! # Localization of both minimizers, and the comparison of scales -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v : ℝ → ℝ} {A C c : ℝ} {m n J : ℕ}

/-- $n\cdot n^{-112/100}m_0\le m_0^{7/10}$ up to constants. -/
theorem drift_small (hA : 0 < slopeEnergy f') (K : ℝ) : ∀ᶠ n : ℕ in atTop,
    bestCount f' n * (K * (n:ℝ) ^ (-(112 / 100) : ℝ)) ≤ bestCount f' n ^ (7 / 10 : ℝ) / n := by
  set a := (slopeEnergy f' / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  filter_upwards [ord_small (a * |K|) (a := 1 / 3 - 12 / 100) (b := 7 / 30) (ε := a ^ (7 / 10 : ℝ))
    (by norm_num) (by positivity), eventually_ge_atTop 1] with n h h1
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  have h2 := h (a * |K| * (n:ℝ) ^ (1 / 3 - 12 / 100 : ℝ)) ⟨by positivity, le_rfl⟩
  rw [le_div_iff₀ hn, bestCount_eq hA, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]
  have e : (n:ℝ) ^ (1 / 3 - 12 / 100 : ℝ) = (n:ℝ) ^ (1 / 3 : ℝ) * (n:ℝ) ^ (-(112 / 100) : ℝ) * n := by
    rw [← rpow_add hn, ← rpow_add_one hn.ne']; norm_num
  rw [show (1 / 3 * (7 / 10) : ℝ) = 7 / 30 by norm_num]
  refine le_trans ?_ h2
  rw [e]
  have := le_abs_self K
  calc _ = a * K * ((n:ℝ) ^ (1 / 3 : ℝ) * (n:ℝ) ^ (-(112 / 100) : ℝ) * n) := by ring
    _ ≤ _ := by gcongr

/-- **Localization** with an error that grows linearly away from m₀. -/
theorem local_window (hA : 0 < slopeEnergy f') {K : ℝ} (hK : 0 ≤ K) : ∀ᶠ n : ℕ in atTop,
    ∀ Y : ℕ → ℝ, (∀ m ∈ menu n, |Y m| ≤ 1 / 60 * smoothRisk f' n m) →
      (∀ m, CloseTo f' n m → |Y m| ≤ 2 * bestCount f' n ^ (11 / 20 : ℝ) / n +
        K * (n:ℝ) ^ (-(112 / 100) : ℝ) * |(m:ℝ) - bestCount f' n|) → ∀ m ∈ menu n,
      (∀ k ∈ menu n, smoothRisk f' n m + Y m ≤ smoothRisk f' n k + Y k) →
      m ∈ window f' (1 / 20) n := by
  filter_upwards [localize hA (α := 1) one_pos (by norm_num : (0:ℝ) < 1 / 5), drift_small hA K,
    near_menu hA, ceil_facts hA, window_near hA (by norm_num : (1 / 5 : ℝ) < 1 / 4),
    (tendsto_bestCount hA).eventually_ge_atTop 1, eventually_ge_atTop 1,
    (tendsto_bestCount_rpow hA (by norm_num : (0:ℝ) < 1 / 20)).eventually_ge_atTop 40]
    with n h1 h2 h3 ⟨c1, c2⟩ h5 h6 h7 h8 Y hY hY' m hm hmin
  have hn : (0:ℝ) < n := by exact_mod_cast h7
  set M := bestCount f' n
  have hM : 0 < M := by linarith
  set b := K * (n:ℝ) ^ (-(112 / 100) : ℝ)
  have hb : 0 ≤ b := by positivity
  have pw {r s : ℝ} (h : r ≤ s) : M ^ r ≤ M ^ s := rpow_le_rpow_of_exponent_le h6 h
  have hw : m ∈ window f' (1 / 5) n := by
    refine h1 Y hY (fun k hk => (hY' k hk).trans ?_) m hm (by simpa using hmin)
    have k1 : b * |(k:ℝ) - M| ≤ M ^ (7 / 10 : ℝ) / n / 2 := by
      calc _ ≤ b * (M / 2) := mul_le_mul_of_nonneg_left hk hb
        _ = M * b / 2 := by ring
        _ ≤ _ := by gcongr
    have k2 : 2 * M ^ (11 / 20 : ℝ) ≤ M ^ (7 / 10 : ℝ) / 2 := by
      have : M ^ (7 / 10 : ℝ) = M ^ (13 / 20 : ℝ) * M ^ (1 / 20 : ℝ) := by rw [← rpow_add hM]; norm_num
      rw [this]
      have h9 := pw (show (11 / 20 : ℝ) ≤ 13 / 20 by norm_num)
      have : 0 ≤ M ^ (11 / 20 : ℝ) := by positivity
      nlinarith
    have k3 := div_le_div_of_nonneg_right k2 hn.le
    rw [show (1 / 2 + 1 / 5 : ℝ) = 7 / 10 by norm_num]
    have : M ^ (7 / 10 : ℝ) / 2 / n = M ^ (7 / 10 : ℝ) / n / 2 := by ring
    linarith
  have hc := h5 m hw
  set k := ⌈M⌉₊
  have hle := hmin k (h3 k c1)
  have a1 := (abs_le.mp (hY' m hc)).1
  have a2 := (abs_le.mp (hY' k c1)).2
  have a3 := (gap_near hA h7 hc).1
  have a4 : |(k:ℝ) - M| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [Nat.le_ceil M])]
    linarith [(Nat.ceil_lt_add_one hM.le).le]
  have a5 : b * |(k:ℝ) - M| ≤ b := by simpa using mul_le_mul_of_nonneg_left a4 hb
  set x := |(m:ℝ) - M|
  have hx : (0:ℝ) ≤ x := abs_nonneg _
  have ex : ((m:ℝ) - M) ^ 2 = x ^ 2 := (sq_abs _).symm
  rw [ex] at a3
  have eg (y : ℝ) : smoothRisk f' n y = floorRisk f' n + gap f' n y := by rw [gap]; ring
  rw [eg, eg] at hle
  have a6 : x ^ 2 / (2 * M * n) ≤ 4 / (M * n) + 4 * M ^ (11 / 20 : ℝ) / n + b * x + b := by
    have : 2 * M ^ (11 / 20 : ℝ) / n + 2 * M ^ (11 / 20 : ℝ) / n = 4 * M ^ (11 / 20 : ℝ) / n := by ring
    linarith
  set q := M * b * n with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ M ^ (7 / 10 : ℝ) := by rwa [le_div_iff₀ hn] at h2
  have a7 : x ^ 2 ≤ 8 + 8 * (M * M ^ (11 / 20 : ℝ)) + 2 * q * x + 2 * q := by
    have := mul_le_mul_of_nonneg_left a6 (by positivity : 0 ≤ 2 * M * n)
    have e1 : 2 * M * n * (x ^ 2 / (2 * M * n)) = x ^ 2 := by field_simp
    have e2 : 2 * M * n * (4 / (M * n) + 4 * M ^ (11 / 20 : ℝ) / n + b * x + b) =
        8 + 8 * (M * M ^ (11 / 20 : ℝ)) + 2 * q * x + 2 * q := by simp only [hq]; field_simp; ring
    rwa [e1, e2] at this
  have b1 : M * M ^ (11 / 20 : ℝ) = M ^ (31 / 20 : ℝ) := by
    rw [← rpow_one_add' hM.le (by norm_num)]; norm_num
  have b2 : q ^ 2 ≤ M ^ (31 / 20 : ℝ) := by
    calc _ ≤ (M ^ (7 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ hq0 hq1 2
      _ = M ^ (7 / 5 : ℝ) := by rw [← rpow_natCast, ← rpow_mul hM.le]; norm_num
      _ ≤ _ := pw (by norm_num)
  have b3 : q ≤ M ^ (31 / 20 : ℝ) := hq1.trans (pw (by norm_num))
  have b4 : 1 ≤ M ^ (31 / 20 : ℝ) := one_le_rpow h6 (by norm_num)
  have b5 : x ^ 2 ≤ 40 * M ^ (31 / 20 : ℝ) := by
    rw [b1] at a7
    nlinarith [sq_nonneg (x - 2 * q)]
  rw [mem_window]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc x ^ 2 ≤ 40 * M ^ (31 / 20 : ℝ) := b5
    _ ≤ M ^ (1 / 20 : ℝ) * M ^ (31 / 20 : ℝ) := by gcongr
    _ = _ := by rw [← rpow_natCast, ← rpow_mul hM.le, ← rpow_add hM]; norm_num

/-- $n^{-5/6}$ in terms of m₀. -/
theorem five_sixths (hA : 0 < slopeEnergy f') (hn : 0 < n) : (n:ℝ) ^ (-(5 / 6) : ℝ) =
    (√((slopeEnergy f' / 6) ^ (1/3 : ℝ)))⁻¹ * (√(bestCount f' n) / n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < (slopeEnergy f' / 6) ^ (1/3 : ℝ) := by positivity
  have : 0 < √((slopeEnergy f' / 6) ^ (1/3 : ℝ)) := sqrt_pos.mpr ha
  rw [bestCount_eq hA, sqrt_mul ha.le, sqrt_eq_rpow ((n:ℝ) ^ _), ← rpow_mul hn'.le, mul_div_assoc,
    ← rpow_sub_one hn'.ne', ← mul_assoc, inv_mul_cancel₀ this.ne', one_mul]
  norm_num

/-- The error off the exceptional grids is below the gap. -/
theorem below_gap (hA : 0 < slopeEnergy f') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    2 * (n:ℝ) ^ (-(5 / 6 + 1 / 200) : ℝ) ≤ ε * Gap.gapScale f' n := by
  set a := (slopeEnergy f' / 6) ^ (1/3 : ℝ) with had
  have ha : 0 < a := by positivity
  have hsa : 0 < √a := sqrt_pos.mpr ha
  filter_upwards [eventually_log_le (1 / 2) (by norm_num : (0:ℝ) < 1 / 200)
    (show 0 < ε * √a / 2 by positivity), eventually_log_ge 1, eventually_ge_atTop 1] with n h1 h2 h3
  have hn : (0:ℝ) < n := by exact_mod_cast h3
  rw [← sqrt_eq_rpow] at h1
  have hl : 0 < √(log n) := sqrt_pos.mpr (by linarith)
  have h5 := five_sixths hA h3
  have e : Gap.gapScale f' n = √a * (n:ℝ) ^ (-(5 / 6) : ℝ) / √(log n) := by
    rw [h5, Gap.gapScale, ← mul_assoc, mul_inv_cancel₀ hsa.ne', one_mul, div_div]
  rw [e, mul_div_assoc', le_div_iff₀ hl, neg_add, rpow_add hn]
  have hp : (n:ℝ) ^ (-(1 / 200) : ℝ) * (n:ℝ) ^ (1 / 200 : ℝ) = 1 := by rw [← rpow_add hn]; norm_num
  calc _ ≤ 2 * ((n:ℝ) ^ (-(5 / 6) : ℝ) * (n:ℝ) ^ (-(1 / 200) : ℝ)) *
        (ε * √a / 2 * (n:ℝ) ^ (1 / 200 : ℝ)) := by gcongr
    _ = ε * √a * (n:ℝ) ^ (-(5 / 6) : ℝ) * ((n:ℝ) ^ (-(1 / 200) : ℝ) * (n:ℝ) ^ (1 / 200 : ℝ)) := by ring
    _ = _ := by rw [hp]; ring

end OracleCount.RegularSecond.Spline
