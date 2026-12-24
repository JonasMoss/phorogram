module

public import SlopeRule.Energy
public import SlopeRule.Spline

/-! # A bound on the bins from the data

`dataWidth X s` is computed from the sample X and any slope s. If the slope is consistent, all
minimizers of the criterion with this bound have the risk of the oracle (`data_cap`), for every
density in H¹[0,1]. The rule is the same for all densities. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f s : ℝ → ℝ} {n m M : ℕ} {X : Fin n → ℝ} {B C : Bins}

/-! ### The rule -/

/-- The number of frequencies of the pilot slope, about n^{1/6}. -/
def lowFreq (n : ℕ) : ℕ := Nat.sqrt ⌊cbrt n⌋₊

/-- The estimated error of the slope s at the scale n^{-1/3}: the distance to the cosine slope, the
energy between the frequencies n^{1/6} and n^{1/3}, and n^{-1/6}. -/
def capScore {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ :=
  sqDist s (cosSlope (lowFreq n) X) + max (midEnergy (lowFreq n) ⌊cbrt n⌋₊ X) 0 + 1 / √(cbrt n)

/-- The largest j with 2^j ≤ score^{-1/8}, or 0. -/
def capLevel {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) : ℕ :=
  Nat.log 2 ⌊capScore X s ^ (-(1/8):ℝ)⌋₊

/-- The bound on the length of the bins, with a constant factor a ≥ 1. -/
def dataWidth {n : ℕ} (a : ℝ) (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ :=
  a * 2 ^ capLevel X s * (1 / cbrt n)

/-! ### Comparison on one sample -/

theorem lowPart_ac (hf : MemLp f 2 unitVol) (M : ℕ) :
    AbsolutelyContinuousOnInterval (lowPart M f) 0 1 := by
  have e : deriv (lowPart M f) = lowSlope M f := funext fun x => (lowPart_deriv hf M x).deriv
  have hc : ContDiff ℝ 1 (lowPart M f) := contDiff_one_iff_deriv.mpr
    ⟨fun x => (lowPart_deriv hf M x).differentiableAt, e ▸ sinePoly_cont _ _⟩
  exact hc.contDiffOn.absolutelyContinuousOnInterval

/-- The part of the slope above the frequency M, tested against the gap. -/
theorem high_parts (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hB : FreePartition B) (hC : FreePartition C) (M : ℕ) :
    (∫ x in (0:ℝ)..1, gapF X B x * (lowSlope M f x - deriv f x)) -
        ∫ x in (0:ℝ)..1, gapF X C x * (lowSlope M f x - deriv f x) ≤
      (√(histLoss f X B) + √(histLoss f X C)) * √(sqDist (lowPart M f) f) := by
  have hf := h1_memLp h
  have hP := lowPart_ac hf M
  have e : deriv (lowPart M f) = lowSlope M f := funext fun x => (lowPart_deriv hf M x).deriv
  have hl : MemLp (lowPart M f) 2 unitVol := by
    have hc : Continuous (lowPart M f) := continuous_iff_continuousAt.mpr fun x =>
      (lowPart_deriv hf M x).continuousAt
    exact FrequencyRule.cont_memLp hc
  have hr := hl.sub hf
  have hs : MemLp (lowSlope M f) 2 unitVol := sinePoly_memLp _ _
  have key {A : Bins} (hA : FreePartition A) :
      ∫ x in (0:ℝ)..1, gapF X A x * (lowSlope M f x - deriv f x) =
        (∫ x in (0:ℝ)..1, (histogram X A x - f x) * (lowPart M f x - f x)) +
          ((∫ x in (0:ℝ)..1, f x * (lowPart M f x - f x)) -
            ((∑ i, lowPart M f (X i)) / n - (∑ i, f (X i)) / n)) := by
    have hg := gap_memLp hA X
    have hh := histogram_memLp X A
    have k1 := gap_parts_ac hn hX hA hP
    have k2 := gap_parts_ac hn hX hA h.ac
    rw [e] at k1
    have e1 : ∫ x in (0:ℝ)..1, gapF X A x * (lowSlope M f x - deriv f x) =
        (∫ x in (0:ℝ)..1, gapF X A x * lowSlope M f x) - ∫ x in (0:ℝ)..1, gapF X A x * deriv f x := by
      rw [← intervalIntegral.integral_sub (FrequencyRule.mul_int hg hs)
        (FrequencyRule.mul_int hg (deriv_memLp h))]
      exact intervalIntegral.integral_congr fun x _ => mul_sub _ _ _
    have e2 : (∫ x in (0:ℝ)..1, histogram X A x * lowPart M f x) -
        ∫ x in (0:ℝ)..1, histogram X A x * f x =
        (∫ x in (0:ℝ)..1, (histogram X A x - f x) * (lowPart M f x - f x)) +
          ∫ x in (0:ℝ)..1, f x * (lowPart M f x - f x) := by
      rw [← intervalIntegral.integral_sub (FrequencyRule.mul_int hh hl)
        (FrequencyRule.mul_int hh hf)]
      refine Eq.trans ?_ (intervalIntegral.integral_add
        (FrequencyRule.mul_int (hh.sub hf) hr) (FrequencyRule.mul_int hf hr))
      refine intervalIntegral.integral_congr fun x _ => ?_
      change _ = (histogram X A x - f x) * (lowPart M f x - f x) + f x * (lowPart M f x - f x)
      ring
    rw [e1, ← k1, ← k2]; linarith
  have cs {A : Bins} : |∫ x in (0:ℝ)..1, (histogram X A x - f x) * (lowPart M f x - f x)| ≤
      √(histLoss f X A) * √(sqDist (lowPart M f) f) := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    simp_rw [abs_mul]
    exact unit_cauchy ((histogram_memLp X A).sub hf) hr
  rw [key hB, key hC]
  linarith [(abs_le.mp (cs (A := B))).2, (abs_le.mp (cs (A := C))).1]

/-- **Comparison on one sample.** The error of the slope counts only up to the frequency M. -/
theorem slope_compare_low (h : H1Density f) (hn : 0 < n) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hs : MemLp s 2 unitVol) {w τ κ : ℝ} {D : ℝ → ℝ} (hD : ErrBound f X w D)
    (hD2 : MemLp D 2 unitVol) (hw : 0 ≤ w) (hB : Short w B) (hC : Short w C)
    (hBC : slopeCrit X s B ≤ slopeCrit X s C + τ) (M : ℕ)
    (hκ : 0 < κ) :
    (1 - κ) * histLoss f X B ≤ (1 + κ) * histLoss f X C + 2 / κ * sqDist (lowPart M f) f + (τ +
      4 * (√(8 * (∫ x in (0:ℝ)..1, D x ^ 2) + 8 * w ^ 4 * ∫ x in (0:ℝ)..1, deriv f x ^ 2) *
        √(sqDist s (lowSlope M f)))) := by
  have hd := deriv_memLp h
  have hl : MemLp (lowSlope M f) 2 unitVol := sinePoly_memLp _ _
  have e {A : Bins} (hA : FreePartition A) : slopeCrit X (deriv f) A = slopeCrit X s A +
      2 * (∫ x in (0:ℝ)..1, gapF X A x * (s x - lowSlope M f x)) +
      2 * ∫ x in (0:ℝ)..1, gapF X A x * (lowSlope M f x - deriv f x) := by
    have hg := gap_memLp hA X
    have k : (∫ x in (0:ℝ)..1, gapF X A x * (s x - lowSlope M f x)) +
        ∫ x in (0:ℝ)..1, gapF X A x * (lowSlope M f x - deriv f x) =
        (∫ x in (0:ℝ)..1, gapF X A x * s x) - ∫ x in (0:ℝ)..1, gapF X A x * deriv f x := by
      rw [← intervalIntegral.integral_sub (FrequencyRule.mul_int hg hs)
        (FrequencyRule.mul_int hg hd)]
      refine Eq.trans (intervalIntegral.integral_add (FrequencyRule.mul_int hg (hs.sub hl))
        (FrequencyRule.mul_int hg (hl.sub hd))).symm ?_
      exact intervalIntegral.integral_congr fun x _ => by simp only [Pi.sub_apply]; ring
    rw [slopeCrit, slopeCrit]; linarith
  have cs {A : Bins} (hA : Short w A) :
      |∫ x in (0:ℝ)..1, gapF X A x * (s x - lowSlope M f x)| ≤
        √(8 * (∫ x in (0:ℝ)..1, D x ^ 2) + 8 * w ^ 4 * ∫ x in (0:ℝ)..1, deriv f x ^ 2) *
          √(sqDist s (lowSlope M f)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    simp_rw [abs_mul]
    exact (unit_cauchy (gap_memLp hA.1 X) (hs.sub hl)).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (gap_sq h hX hA hD hD2 hw)) (Real.sqrt_nonneg _))
  have hy (A : Bins) : 2 * (√(histLoss f X A) * √(sqDist (lowPart M f) f)) ≤
      κ * histLoss f X A + 1 / κ * sqDist (lowPart M f) f := by
    have h1 : 0 ≤ 1 / κ * (κ * √(histLoss f X A) - √(sqDist (lowPart M f) f)) ^ 2 := by positivity
    have h2 : 1 / κ * (κ * √(histLoss f X A) - √(sqDist (lowPart M f) f)) ^ 2 =
        κ * √(histLoss f X A) ^ 2 + 1 / κ * √(sqDist (lowPart M f) f) ^ 2 -
          2 * (√(histLoss f X A) * √(sqDist (lowPart M f) f)) := by field_simp; ring
    rw [h2, Real.sq_sqrt (histLoss_nonneg _ _ _), Real.sq_sqrt (sqDist_nonneg _ _)] at h1
    linarith
  have k1 := (abs_le.mp (cs hB)).2
  have k2 := (abs_le.mp (cs hC)).1
  have k3 := high_parts h hn hX hB.1 hC.1 M
  have k4 := hBC
  have k5 := histLoss_slope h hn hX hB.1
  have k6 := histLoss_slope h hn hX hC.1
  rw [e hB.1] at k5
  rw [e hC.1] at k6
  have k7 : 2 / κ * sqDist (lowPart M f) f = 2 * (1 / κ * sqDist (lowPart M f) f) := by ring
  rw [k7]
  linarith [hy B, hy C]

/-! ### The size of the bound -/

theorem capScore_ge (X : Fin n → ℝ) (s : ℝ → ℝ) : 1 / √(cbrt n) ≤ capScore X s := by
  have := sqDist_nonneg s (cosSlope (lowFreq n) X)
  have := le_max_right (midEnergy (lowFreq n) ⌊cbrt n⌋₊ X) 0
  unfold capScore; linarith

theorem capScore_pos (hn : 1 ≤ n) (X : Fin n → ℝ) (s : ℝ → ℝ) : 0 < capScore X s := by
  have := cbrt_ge_one hn
  exact lt_of_lt_of_le (by positivity) (capScore_ge X s)

private theorem rpow_eighth {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b ≤ a ^ (-(1/8):ℝ) ↔ b ^ 8 * a ≤ 1 := by
  have h1 : 0 < a ^ (-(1/8):ℝ) := Real.rpow_pos_of_pos ha _
  have h2 : (a ^ (-(1/8):ℝ)) ^ 8 = a⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_neg_one]; norm_num
  rw [← pow_le_pow_iff_left₀ hb.le h1.le (by norm_num : 8 ≠ 0), h2, ← one_div, le_div_iff₀ ha]

theorem capLevel_spec (hn : 1 ≤ n) (X : Fin n → ℝ) (s : ℝ → ℝ) :
    capLevel X s = 0 ∨ ((2:ℝ) ^ capLevel X s) ^ 8 * capScore X s ≤ 1 := by
  rcases Nat.eq_zero_or_pos (capLevel X s) with h0 | h0
  · exact Or.inl h0
  refine Or.inr ((rpow_eighth (capScore_pos hn X s) (by positivity)).mp ?_)
  have hk : ⌊capScore X s ^ (-(1/8):ℝ)⌋₊ ≠ 0 := by
    intro h1; rw [capLevel, h1] at h0; simp at h0
  have h2 : 2 ^ capLevel X s ≤ ⌊capScore X s ^ (-(1/8):ℝ)⌋₊ := Nat.pow_log_le_self 2 hk
  calc (2:ℝ) ^ capLevel X s ≤ ⌊capScore X s ^ (-(1/8):ℝ)⌋₊ := by exact_mod_cast h2
    _ ≤ _ := Nat.floor_le (Real.rpow_nonneg (capScore_pos hn X s).le _)

theorem capLevel_ge (hn : 1 ≤ n) {j : ℕ} (hj : ((2:ℝ) ^ j) ^ 8 * capScore X s ≤ 1) :
    j ≤ capLevel X s := by
  have h1 := (rpow_eighth (capScore_pos hn X s) (by positivity)).mpr hj
  have h2 : 2 ^ j ≤ ⌊capScore X s ^ (-(1/8):ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  exact Nat.le_log_of_pow_le (by norm_num) h2

theorem capLevel_le (hn : 1 ≤ n) (X : Fin n → ℝ) (s : ℝ → ℝ) :
    capLevel X s ≤ Nat.log 2 ⌊cbrt n⌋₊ := by
  have hT := cbrt_ge_one hn
  rcases capLevel_spec hn X s with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  refine Nat.le_log_of_pow_le (by norm_num) (Nat.le_floor ?_)
  push_cast
  set b := (2:ℝ) ^ capLevel X s
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hS : 0 < √(cbrt n) := by positivity
  have h1 := (mul_le_mul_of_nonneg_left (capScore_ge X s) (by positivity : 0 ≤ b ^ 8)).trans h0
  rw [mul_one_div, div_le_one hS] at h1
  calc b ≤ b ^ 8 := le_self_pow₀ hb (by norm_num)
    _ ≤ √(cbrt n) := h1
    _ ≤ cbrt n := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

theorem capLevel_root (hn : 1 ≤ n) (X : Fin n → ℝ) (s : ℝ → ℝ) :
    ((2:ℝ) ^ capLevel X s) ^ 8 ≤ √(cbrt n) := by
  have hT := cbrt_ge_one hn
  rcases capLevel_spec hn X s with h0 | h0
  · rw [h0]; simpa using Real.one_le_sqrt.mpr hT
  have hS : 0 < √(cbrt n) := by positivity
  have h1 := (mul_le_mul_of_nonneg_left (capScore_ge X s)
    (by positivity : 0 ≤ ((2:ℝ) ^ capLevel X s) ^ 8)).trans h0
  rwa [mul_one_div, div_le_one hS] at h1

/-- For large n the bound is at most 1. -/
theorem capLevel_le_div {a : ℝ} (hn : 1 ≤ n) (ha : 1 ≤ a) (haT : a ^ 2 ≤ cbrt n) (X : Fin n → ℝ)
    (s : ℝ → ℝ) : capLevel X s ≤ Nat.log 2 ⌊cbrt n / a⌋₊ := by
  have hT := cbrt_ge_one hn
  refine Nat.le_log_of_pow_le (by norm_num) (Nat.le_floor ?_)
  push_cast
  have h1 : a ≤ √(cbrt n) := Real.le_sqrt_of_sq_le haT
  have h2 : (2:ℝ) ^ capLevel X s ≤ √(cbrt n) :=
    (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)).trans (capLevel_root hn X s)
  rw [le_div_iff₀ (by linarith)]
  calc _ ≤ √(cbrt n) * √(cbrt n) := by gcongr
    _ = cbrt n := Real.mul_self_sqrt (by linarith)

/-- For n < 2^48 the bound is a n^{-1/3}. -/
theorem dataWidth_small (hn : 1 ≤ n) (h : n < 2 ^ 48) (a : ℝ) (X : Fin n → ℝ) (s : ℝ → ℝ) :
    dataWidth a X s = a * (1 / cbrt n) := by
  have h0 : capLevel X s = 0 := by
    by_contra hne
    have h1 := capLevel_root hn X s
    have h2 : (2:ℝ) ^ 1 ≤ 2 ^ capLevel X s := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : ((2:ℝ) ^ 1) ^ 8 ≤ √(cbrt n) := (by gcongr : ((2:ℝ) ^ 1) ^ 8 ≤ _).trans h1
    have h4 : (((2:ℝ) ^ 1) ^ 8) ^ 2 ≤ cbrt n := (Real.le_sqrt' (by positivity)).mp h3
    have h5 : ((((2:ℝ) ^ 1) ^ 8) ^ 2) ^ 3 ≤ cbrt n ^ 3 := by gcongr
    rw [← cbrt_cube n] at h5
    have h6 : (n:ℝ) < 2 ^ 48 := by exact_mod_cast h
    norm_num at h5 h6
    linarith
  rw [dataWidth, h0, pow_zero, mul_one]

/-- What the bound does to the errors that the score sees. -/
theorem cap_seen {b A S κ Δ x : ℝ} (hb : b = 1 ∨ b ^ 8 * A ≤ 1) (hS : 0 < S) (hA : 1 / S ≤ A)
    (hκ : 0 < κ) (hΔ : 0 ≤ Δ) (h0 : 0 ≤ x) (hx : x ≤ A + Δ) :
    b ^ 4 * x ≤ κ * (1 + S * Δ) + (1 + 1 / κ) * x := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  rcases hb with rfl | hb
  · have : 0 ≤ κ * (1 + S * Δ) + 1 / κ * x := by positivity
    linarith
  have h1 : b ^ 4 ≤ κ * b ^ 8 + 1 / κ := by
    have h2 : 0 ≤ 1 / κ * (κ * b ^ 4 - 1) ^ 2 + b ^ 4 := by positivity
    have h3 : 1 / κ * (κ * b ^ 4 - 1) ^ 2 + b ^ 4 = κ * b ^ 8 + 1 / κ - b ^ 4 := by
      field_simp; ring
    linarith
  have h4 : b ^ 8 ≤ S := by
    have : b ^ 8 * (1 / S) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hA (by positivity)).trans hb
    rwa [mul_one_div, div_le_one hS] at this
  have h5 : b ^ 8 * x ≤ 1 + S * Δ := by
    calc _ ≤ b ^ 8 * (A + Δ) := by gcongr
      _ = b ^ 8 * A + b ^ 8 * Δ := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ (κ * b ^ 8 + 1 / κ) * x := by gcongr
    _ = κ * (b ^ 8 * x) + 1 / κ * x := by ring
    _ ≤ κ * (1 + S * Δ) + 1 / κ * x := by gcongr
    _ ≤ _ := by linarith

theorem cap_noise {b A S x : ℝ} (hb1 : 1 ≤ b) (hb : b = 1 ∨ b ^ 8 * A ≤ 1) (hS : 0 < S)
    (hA : 1 / S ≤ A) (h0 : 0 ≤ x) : b ^ 4 * x ≤ (1 + S) * x := by
  refine mul_le_mul_of_nonneg_right ?_ h0
  rcases hb with rfl | hb
  · linarith
  have : b ^ 8 * (1 / S) ≤ 1 := (mul_le_mul_of_nonneg_left hA (by positivity)).trans hb
  rw [mul_one_div, div_le_one hS] at this
  linarith [pow_le_pow_right₀ hb1 (by norm_num : 4 ≤ 8)]

theorem sqDist_tri {u v w : ℝ → ℝ} (hu : MemLp u 2 unitVol) (hv : MemLp v 2 unitVol)
    (hw : MemLp w 2 unitVol) : sqDist u w ≤ 2 * sqDist u v + 2 * sqDist v w := by
  have h1 := memLp_sq_int (hu.sub hw)
  have h2 := memLp_sq_int (hu.sub hv)
  have h3 := memLp_sq_int (hv.sub hw)
  have h4 : ∫ x in (0:ℝ)..1, (2 * (u x - v x) ^ 2 + 2 * (v x - w x) ^ 2) =
      2 * sqDist u v + 2 * sqDist v w := by
    have := intervalIntegral.integral_add (h2.const_mul 2) (h3.const_mul 2)
    simp only [intervalIntegral.integral_const_mul] at this
    exact this
  rw [← h4]
  refine intervalIntegral.integral_mono_on zero_le_one h1
    ((h2.const_mul 2).add (h3.const_mul 2)) fun x _ => ?_
  nlinarith [sq_nonneg (u x - v x - (v x - w x))]

end OracleCount.SlopeRule
