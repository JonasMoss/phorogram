import TameRate.Pole

/-! # The rates of the best bins at the pole x^(-β)

The integral Mₙ of (1-β) x^(-β) is of order n^(-2/3) for β < 1/4, n^(-2/3) log n for β = 1/4, and n^(-(1-2β)/(1-β))
for 1/4 < β < 1/2. The two terms of the minimum cross at a distance of order n^(-1/(1-β)). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {β : ℝ} {n : ℕ} {a b d : ℕ → ℝ}

/-- a(n) lies between two positive multiples of b(n) for all large n. -/
def SameOrder (a b : ℕ → ℝ) : Prop := ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * b n ≤ a n ∧ a n ≤ C * b n

theorem SameOrder.trans (h : SameOrder a b) (h' : SameOrder b d) (hb : ∀ n, 0 ≤ b n) : SameOrder a d := by
  obtain ⟨c, C, hc, h⟩ := h
  obtain ⟨c', C', hc', h'⟩ := h'
  refine ⟨c*c', max C 0*C', by positivity, ?_⟩
  filter_upwards [h, h'] with n h1 h2
  constructor
  · rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h2.1 hc.le).trans h1.1
  · rw [mul_assoc]
    exact (h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb n))).trans
      (mul_le_mul_of_nonneg_left h2.2 (le_max_right _ _))

theorem HasOrder.both {f : ℝ → ℝ} (h : HasOrder f) :
    SameOrder (fun n => ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n) (M f) ∧ SameOrder (fixedLoss f) (M f) := by
  obtain ⟨c, C, hc, h⟩ := h
  exact ⟨⟨c, C, hc, h.mono fun n h => ⟨h.1, h.2.1.trans h.2.2⟩⟩, ⟨c, C, hc, h.mono fun n h => ⟨h.1.trans h.2.1, h.2.2⟩⟩⟩

theorem pow_sdens (h1 : β < 1/2) : SDens (Shape.pow β) := by
  have hS := Infinite.cut_sDens (Shape.pow_dens h1)
  rwa [cut_pow] at hS

theorem M_nonneg (h1 : β < 1/2) (n : ℕ) : 0 ≤ M (Shape.pow β) n := low_int_nonneg (pow_sdens h1) n zero_le_one

theorem cross_mem (h1 : β < 1/2) (hn : 0 < n) : 0 < cross β n ∧ cross β n ≤ 1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have : 0 < 1/(1-β) := one_div_pos.mpr (by linarith)
  exact ⟨by unfold cross; positivity, Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)⟩

/-- The integral with the two terms on their sides of the crossing. -/
def split (β : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^(-((1-2*β)/(1-β))) / (1-2*β) + (n:ℝ)^(-(2/3):ℝ) * ∫ x in (cross β n)..1, x^(-((4*β+2)/3))

theorem tail_int (h1 : β < 1/2) (hn : 0 < n) :
    IntervalIntegrable (fun x : ℝ => x^(-((4*β+2)/3))) volume (cross β n) 1 := by
  obtain ⟨z0, z1⟩ := cross_mem h1 hn
  refine intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)
  rw [uIcc_of_le z1]; exact fun h => absurd h.1 (not_le.mpr z0)

theorem M_split (h0 : 0 < β) (h1 : β < 1/2) (hn : 0 < n) :
    lowC β * split β n ≤ M (Shape.pow β) n ∧ M (Shape.pow β) n ≤ split β n := by
  have hS := pow_sdens h1
  obtain ⟨z0, z1⟩ := cross_mem h1 hn
  have i1 : IntervalIntegrable (fun x : ℝ => x^(-(2*β))) volume 0 (cross β n) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 := (tail_int h1 hn).const_mul ((n:ℝ)^(-(2/3):ℝ))
  have e1 : ∫ x in (0:ℝ)..(cross β n), x^(-(2*β)) = (n:ℝ)^(-((1-2*β)/(1-β))) / (1-2*β) := by
    rw [integral_rpow (Or.inl (by linarith)), neg_add_eq_sub, Real.zero_rpow (by linarith), sub_zero, cross_pow]
  have e2 : split β n = (∫ x in (0:ℝ)..(cross β n), x^(-(2*β))) +
      ∫ x in (cross β n)..1, (n:ℝ)^(-(2/3):ℝ) * x^(-((4*β+2)/3)) := by
    rw [split, e1, intervalIntegral.integral_const_mul]
  have hp (x : ℝ) (hx : x ∈ Ioo 0 (cross β n)) := low_pole h0 h1 hn (x := x) ⟨hx.1, hx.2.trans_le z1⟩
  have hq (x : ℝ) (hx : x ∈ Ioo (cross β n) 1) := low_pole h0 h1 hn (x := x) ⟨z0.trans hx.1, hx.2⟩
  rw [M, ← intervalIntegral.integral_add_adjacent_intervals (low_int hS n 0 (cross β n)) (low_int hS n _ 1), e2,
    mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · exact add_le_add
      (intervalIntegral.integral_mono_on_of_le_Ioo z0.le (i1.const_mul _) (low_int hS _ _ _)
        fun x hx => (hp x hx).1 hx.2.le)
      (intervalIntegral.integral_mono_on_of_le_Ioo z1 (i2.const_mul _) (low_int hS _ _ _)
        fun x hx => (hq x hx).2.1 hx.1.le)
  · exact add_le_add
      (intervalIntegral.integral_mono_on_of_le_Ioo z0.le (low_int hS _ _ _) i1 fun x hx => (hp x hx).2.2.1)
      (intervalIntegral.integral_mono_on_of_le_Ioo z1 (low_int hS _ _ _) i2 fun x hx => (hq x hx).2.2.2)

/-- **The weak pole.** -/
theorem M_weak (h0 : 0 < β) (h1 : β < 1/4) : SameOrder (M (Shape.pow β)) fun n => (n:ℝ)^(-(2/3):ℝ) := by
  have h2 : β < 1/2 := by linarith
  have hS := pow_sdens h2
  have hm := M_one_pos hS (Shape.pow_pieces h0) (pow_not_const h0 h2)
  refine ⟨M (Shape.pow β) 1, 1/(1-2*β) + 3/(1-4*β), hm, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  obtain ⟨z0, z1⟩ := cross_mem h2 hn
  refine ⟨by rw [mul_comm]; exact M_ge hS hn, (M_split h0 h2 hn).2.trans ?_⟩
  have a1 : (n:ℝ)^(-((1-2*β)/(1-β))) ≤ (n:ℝ)^(-(2/3):ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg ?_)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have a2 : ∫ x in (cross β n)..1, x^(-((4*β+2)/3)) ≤ 3/(1-4*β) := by
    rw [integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le z1]; exact fun h => absurd h.1 (not_le.mpr z0)⟩),
      Real.one_rpow, show -((4*β+2)/3)+1 = (1-4*β)/3 by ring, div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have : 0 ≤ cross β n ^ ((1-4*β)/3) := by positivity
    linarith
  have h3 : 0 < 1-2*β := by linarith
  rw [split, add_mul]
  refine add_le_add ?_ ?_
  · rw [one_div_mul_eq_div]; gcongr
  · rw [mul_comm (3/(1-4*β))]; gcongr

/-- **The critical pole.** -/
theorem M_log : SameOrder (M (Shape.pow (1/4))) fun n => (n:ℝ)^(-(2/3):ℝ) * Real.log n := by
  have h0 : (0:ℝ) < 1/4 := by norm_num
  have h2 : (1/4:ℝ) < 1/2 := by norm_num
  refine ⟨lowC (1/4), 4, lowC_pos h0 h2, ?_⟩
  have h3 := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop 0, h3] with n hn hlog
  simp only [Function.comp] at hlog
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨z0, z1⟩ := cross_mem h2 hn
  have hp : 0 < (n:ℝ)^(-(2/3):ℝ) := by positivity
  have e : split (1/4) n = (n:ℝ)^(-(2/3):ℝ) * (2 + 4/3*Real.log n) := by
    have e1 : ∫ x in (cross (1/4) n)..1, x^(-((4*(1/4)+2)/3):ℝ) = 4/3*Real.log n := by
      rw [show (-((4*(1/4)+2)/3):ℝ) = -1 by norm_num]
      simp only [Real.rpow_neg_one]
      rw [integral_inv_of_pos z0 one_pos, one_div, Real.log_inv, cross, Real.log_rpow hn']; norm_num
    rw [split, e1]; norm_num; ring
  obtain ⟨b1, b2⟩ := M_split h0 h2 hn
  rw [e] at b1 b2
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hp.le) (lowC_pos h0 h2).le) b1
    linarith
  · refine b2.trans ?_
    have := mul_le_mul_of_nonneg_left (by linarith : 2 + 4/3*Real.log n ≤ 4*Real.log n) hp.le
    linarith

/-- **The strong pole.** -/
theorem M_strong (h0 : 1/4 < β) (h1 : β < 1/2) :
    SameOrder (M (Shape.pow β)) fun n => (n:ℝ)^(-((1-2*β)/(1-β))) := by
  have hb : 0 < β := by linarith
  have h2 : 0 < 1-2*β := by linarith
  have h3 : 0 < 4*β-1 := by linarith
  have h4 : 0 < 1-β := by linarith
  have hc := lowC_pos hb h1
  refine ⟨lowC β/(1-2*β), 1/(1-2*β) + 3/(4*β-1), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨z0, z1⟩ := cross_mem h1 hn
  obtain ⟨b1, b2⟩ := M_split hb h1 hn
  have hi : 0 ≤ ∫ x in (cross β n)..1, x^(-((4*β+2)/3)) :=
    intervalIntegral.integral_nonneg z1 fun x hx => Real.rpow_nonneg (z0.le.trans hx.1) _
  constructor
  · refine le_trans ?_ b1
    have : 0 ≤ (n:ℝ)^(-(2/3):ℝ) * ∫ x in (cross β n)..1, x^(-((4*β+2)/3)) := by positivity
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [split]; linarith
  · refine b2.trans ?_
    have a2 : ∫ x in (cross β n)..1, x^(-((4*β+2)/3)) ≤ 3/(4*β-1) * cross β n ^ ((1-4*β)/3) := by
      rw [integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le z1]; exact fun h => absurd h.1 (not_le.mpr z0)⟩),
        Real.one_rpow, show -((4*β+2)/3)+1 = (1-4*β)/3 by ring]
      have e : (1 - cross β n ^ ((1-4*β)/3))/((1-4*β)/3) = 3/(4*β-1) * (cross β n ^ ((1-4*β)/3) - 1) := by
        have : 1-4*β ≠ 0 := by linarith
        have : 4*β-1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; gcongr; linarith
    have a3 : (n:ℝ)^(-(2/3):ℝ) * cross β n ^ ((1-4*β)/3) = (n:ℝ)^(-((1-2*β)/(1-β))) := by
      rw [cross_pow, ← Real.rpow_add hn']; congr 1; field_simp; ring
    have a4 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ (n:ℝ)^(-(2/3):ℝ))
    have a5 : (n:ℝ)^(-(2/3):ℝ) * (3/(4*β-1) * cross β n ^ ((1-4*β)/3)) =
        3/(4*β-1) * (n:ℝ)^(-((1-2*β)/(1-β))) := by rw [← a3]; ring
    rw [split, add_mul, ← a5, one_div_mul_eq_div]
    linarith

end OracleCount.TameRate
