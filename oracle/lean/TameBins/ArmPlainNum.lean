module

public import TameBins.ZoneInterface
import Mathlib.Tactic

/-!
# The numbers of a cell

A cell is a part of a dyadic shell of length `T` where `f` is between `φ/2` and `φ` and the slope is
between `s` and `2s`, with `s = 2^κ (φ/(n T³))^(1/2)`. Its unit is `T η^(4κ)` with `η = 2^(-1/6)`
(`unit_slo`). With `q = φ T ≤ 2` the sizes of all errors are at most `C √n q^(1/4) θ^κ`, where
`θ = 2^(-1/8)`.
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Zone.Cell

variable {n κ : ℕ} {φ T K : ℝ}

/-- The slope whose unit is the length of the shell, times `2^κ`. -/
def slo (n : ℕ) (φ T : ℝ) (κ : ℕ) : ℝ := 2 ^ κ * √(φ / (n * T ^ 3))

/-- `2^(-1/6)`. -/
def eta : ℝ := (1 / 2) ^ (1 / 6 : ℝ)

/-- `2^(-1/8)`. -/
def tht : ℝ := (1 / 2) ^ (1 / 8 : ℝ)

theorem eta_pos : 0 < eta := by unfold eta; positivity

theorem tht_pos : 0 < tht := by unfold tht; positivity

theorem eta_six : eta ^ 6 = 1 / 2 := by
  rw [eta, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem tht_eight : tht ^ 8 = 1 / 2 := by
  rw [tht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem eta_three : eta ^ 3 = tht ^ 4 := by
  have h1 : (eta ^ 3) ^ 2 = (tht ^ 4) ^ 2 := by rw [← pow_mul, ← pow_mul, eta_six, tht_eight]
  exact (pow_left_inj₀ (pow_nonneg eta_pos.le _) (pow_nonneg tht_pos.le _) two_ne_zero).1 h1

theorem tht_lt : tht < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

theorem eta_lt : eta < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

theorem slo_pos (hn : 0 < n) (hφ : 0 < φ) (hT : 0 < T) (κ : ℕ) : 0 < slo n φ T κ := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold slo; positivity

theorem slo_sq (hn : 0 < n) (hφ : 0 < φ) (hT : 0 < T) (κ : ℕ) :
    slo n φ T κ ^ 2 = 4 ^ κ * (φ / (n * T ^ 3)) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [slo, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm κ, pow_mul]; norm_num

/-- The unit of the cell. -/
theorem unit_slo (hn : 0 < n) (hφ : 0 < φ) (hT : 0 < T) (κ : ℕ) :
    unit n φ (slo n φ T κ) = T * eta ^ (4 * κ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : φ / (n * slo n φ T κ ^ 2) = (T * eta ^ (4 * κ)) ^ 3 := by
    have e : (eta ^ (4 * κ)) ^ 3 = (1 / 4 : ℝ) ^ κ := by
      rw [← pow_mul, show 4 * κ * 3 = 6 * 2 * κ by ring, pow_mul, pow_mul, eta_six]; norm_num
    rw [slo_sq hn hφ hT, mul_pow, e, one_div_pow]
    field_simp
  have h2 : 0 ≤ T * eta ^ (4 * κ) := mul_nonneg hT.le (pow_nonneg eta_pos.le _)
  rw [unit, h1, ← Real.rpow_natCast, ← Real.rpow_mul h2]; norm_num

/-- Twice the slope: the unit is at least half as long. -/
theorem units_two {s a b : ℝ} (hn : 0 < n) (hφ : 0 < φ) (hs : 0 < s) (hab : a ≤ b) :
    units n φ (2 * s) a b ≤ 2 * units n φ s a b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := unit_pos hn hφ hs
  have h2 := unit_pos hn hφ (mul_pos two_pos hs)
  have h3 : unit n φ s / 2 ≤ unit n φ (2 * s) := by
    have c {s : ℝ} (hs : 0 < s) : unit n φ s ^ 3 = φ / (n * s ^ 2) := by
      rw [unit, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    refine le_of_pow_le_pow_left₀ three_ne_zero h2.le ?_
    rw [div_pow, c hs, c (mul_pos two_pos hs)]
    have e : φ / (n * (2 * s) ^ 2) = φ / (n * s ^ 2) / 4 := by field_simp; ring
    rw [e]
    have : 0 < φ / (n * s ^ 2) := by positivity
    linarith
  unfold units
  rw [div_le_iff₀ h2]
  have h4 : 0 ≤ (b - a) / unit n φ s := div_nonneg (sub_nonneg.2 hab) h1.le
  calc b - a = 2 * ((b - a) / unit n φ s) * (unit n φ s / 2) := by field_simp
    _ ≤ _ := by gcongr

/-- `s T = φ 2^κ / √(n q)`. -/
theorem slo_mul (hn : 0 < n) (hφ : 0 < φ) (hT : 0 < T) (κ : ℕ) :
    slo n φ T κ * T * √(n * (φ * T)) = 2 ^ κ * φ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 := slo_pos hn hφ hT κ
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, slo_sq hn hφ hT, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul,
    mul_comm κ, pow_mul]
  field_simp
  norm_num

theorem sqrt_le_fourth {q : ℝ} (h0 : 0 < q) (h2 : q ≤ 2) : √q ≤ 2 * q ^ (1 / 4 : ℝ) := by
  have h3 : q ^ (1 / 4 : ℝ) ≤ 2 := by
    calc q ^ (1 / 4 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow h0.le h2 (by norm_num)
      _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  have e : √q = q ^ (1 / 4 : ℝ) * q ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]; norm_num
  rw [e]; gcongr

theorem fourth_sq {q : ℝ} (h0 : 0 < q) : (q ^ (1 / 4 : ℝ)) ^ 2 = √q := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num

/-- The logarithm is absorbed by a power. -/
theorem log_small {q : ℝ} (h0 : 0 < q) (h2 : q ≤ 2) : q * (1 + Real.posLog (1 / q)) ≤ 4 * √q := by
  have h3 := Real.sqrt_pos.2 h0
  have h4 : √q ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h5 : √q * Real.posLog (1 / q) ≤ 2 := by
    have h6 : Real.log (1 / q) ≤ 2 * √(1 / q) := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show 0 < 1 / q by positivity))
      rw [Real.log_sqrt (by positivity)] at this
      linarith
    have h7 : Real.posLog (1 / q) ≤ 2 * √(1 / q) := by
      rw [Real.posLog]; exact max_le (by positivity) h6
    calc √q * Real.posLog (1 / q) ≤ √q * (2 * √(1 / q)) := by gcongr
      _ = 2 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp
  calc q * (1 + Real.posLog (1 / q)) = √q * (√q + √q * Real.posLog (1 / q)) := by
        nth_rw 1 [← Real.mul_self_sqrt h0.le]; ring
    _ ≤ √q * (2 + 2) := by gcongr
    _ = _ := by ring

theorem geom_small (κ : ℕ) : (1 + κ) * tht ^ (2 * κ) ≤ 6 := by
  have h0 := tht_pos
  have h1 : 1.18 * tht ^ 2 ≤ 1 := by
    refine le_of_pow_le_pow_left₀ four_ne_zero one_pos.le ?_
    rw [mul_pow, ← pow_mul, tht_eight]; norm_num
  have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 0.18 by norm_num) κ
  have h3 : (1.18 * tht ^ 2) ^ κ ≤ 1 := pow_le_one₀ (by positivity) h1
  rw [mul_pow, ← pow_mul] at h3
  have h4 : 0 < tht ^ (2 * κ) := by positivity
  have h5 : (1 + (κ : ℝ)) ≤ 6 * 1.18 ^ κ := by
    norm_num at h2 ⊢
    linarith [Nat.cast_nonneg (α := ℝ) κ]
  calc _ ≤ 6 * 1.18 ^ κ * tht ^ (2 * κ) := by gcongr
    _ = 6 * (1.18 ^ κ * tht ^ (2 * κ)) := by ring
    _ ≤ 6 * 1 := by gcongr
    _ = 6 := by norm_num

/-- **The size of the error in a good zone.** -/
theorem fuzz_le {a b : ℝ} (hn : 0 < n) (hφ : 0 < φ) (hT : 0 < T) (hq : φ * T ≤ 2) (hab : a ≤ b)
    (hb : b - a ≤ T) (κ : ℕ) :
    fuzz n φ (slo n φ T κ) a b ≤ 24 * √(φ * T) * tht ^ (2 * κ) := by
  have h0 := eta_pos
  have h1 := tht_pos
  set q := φ * T
  have hq0 : 0 < q := mul_pos hφ hT
  have hK : units n φ (slo n φ T κ) a b ^ (1 / 4 : ℝ) ≤ (eta ^ κ)⁻¹ := by
    have h2 : units n φ (slo n φ T κ) a b ≤ (eta ^ κ)⁻¹ ^ 4 := by
      rw [units, unit_slo hn hφ hT, div_le_iff₀ (by positivity), inv_pow, ← pow_mul, mul_comm κ]
      rw [mul_left_comm, inv_mul_cancel₀ (by positivity)]
      linarith
    have h3 : 0 ≤ units n φ (slo n φ T κ) a b :=
      div_nonneg (sub_nonneg.2 hab) (unit_pos hn hφ (slo_pos hn hφ hT κ)).le
    refine (Real.rpow_le_rpow h3 h2 (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hlog : Real.posLog (1 / (φ * (T * eta ^ (4 * κ)))) ≤ Real.posLog (1 / q) + κ := by
    have e : 1 / (φ * (T * eta ^ (4 * κ))) = 1 / q * (1 / eta ^ (4 * κ)) := by
      simp only [q]; field_simp
    rw [e]
    refine Real.posLog_mul.trans (add_le_add le_rfl ?_)
    rw [Real.posLog]
    refine max_le (Nat.cast_nonneg _) ?_
    have h2 : Real.log eta = -(1 / 6 * Real.log 2) := by
      rw [eta, Real.log_rpow (by norm_num), one_div (2 : ℝ), Real.log_inv]; ring
    rw [one_div, Real.log_inv, Real.log_pow, h2]
    push_cast
    have := Real.log_two_lt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) κ]
  have hp := Real.posLog_nonneg (x := 1 / q)
  have hp' := Real.posLog_nonneg (x := 1 / (φ * (T * eta ^ (4 * κ))))
  rw [fuzz, unit_slo hn hφ hT]
  calc φ * (T * eta ^ (4 * κ)) * units n φ (slo n φ T κ) a b ^ (1 / 4 : ℝ) *
        (1 + Real.posLog (1 / (φ * (T * eta ^ (4 * κ)))))
      ≤ φ * (T * eta ^ (4 * κ)) * (eta ^ κ)⁻¹ * (1 + (Real.posLog (1 / q) + κ)) := by gcongr
    _ = q * (tht ^ (2 * κ) * tht ^ (2 * κ)) * (1 + (Real.posLog (1 / q) + κ)) := by
        have e : eta ^ (4 * κ) * (eta ^ κ)⁻¹ = tht ^ (2 * κ) * tht ^ (2 * κ) := by
          rw [← pow_add, show 2 * κ + 2 * κ = 4 * κ by ring, pow_mul tht, ← eta_three, ← pow_mul,
            show 4 * κ = 3 * κ + κ by ring, pow_add]
          field_simp
        rw [← e]; simp only [q]; ring
    _ ≤ q * (tht ^ (2 * κ) * tht ^ (2 * κ)) * ((1 + Real.posLog (1 / q)) * (1 + κ)) := by
        gcongr
        nlinarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) κ)]
    _ = q * (1 + Real.posLog (1 / q)) * ((1 + κ) * tht ^ (2 * κ)) * tht ^ (2 * κ) := by ring
    _ ≤ 4 * √q * 6 * tht ^ (2 * κ) := by
        have h2 := log_small hq0 hq
        have h3 := geom_small κ
        have h4 : 0 ≤ q * (1 + Real.posLog (1 / q)) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity) (by positivity))
          (by positivity)
    _ = _ := by ring

/-- A zone with at least one unit has many observations in each unit. -/
theorem units_sq_le {f : ℝ → ℝ} {s a b : ℝ} (hn : 0 < n) (h : IsZone f φ s a b) :
    units n φ s a b ^ 2 ≤ n * φ * unit n φ s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ := h.pos
  have hs := h.slope_pos
  have hu := unit_pos hn hφ hs
  have h1 : s * (b - a) ≤ φ := by
    have ha := left_mem_Icc.2 h.lt.le
    have hb := right_mem_Icc.2 h.lt.le
    have := h.low a ha; have := h.low b hb; have := h.top a ha; have := h.top b hb
    rcases h.slope with k | k <;> linarith [(k a ha b hb h.lt.le).1]
  have c : unit n φ s ^ 3 * (n * s ^ 2) = φ := by
    rw [unit, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    field_simp
  have h2 : (s * (b - a)) ^ 2 ≤ φ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hs.le (sub_nonneg.2 h.lt.le)) h1 2
  rw [units, div_pow, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (show 0 < s ^ 2 by positivity)
  calc (b - a) ^ 2 * s ^ 2 = (s * (b - a)) ^ 2 := by ring
    _ ≤ φ ^ 2 := h2
    _ = φ * (unit n φ s ^ 3 * (n * s ^ 2)) := by rw [c]; ring
    _ = _ := by ring

end TameBins.Zone.Cell
