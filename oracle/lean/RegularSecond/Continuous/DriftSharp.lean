module
public import RegularSecond.Continuous.DriftLocate
public import RegularSecond.Aggregate.PhaseDiagL1

/-! # Accuracy away from the exceptional real frequencies

At a half-log moment the diagonal error is negligible on the scale
$n^{-5/6}/\sqrt{\log n}$, uniformly over the grid origins. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
variable {U : Set ℝ} {f v : ℝ → ℝ} {C c η : ℝ}

private theorem below_log {B p : ℝ} (hB : 0 ≤ B) (hp : 0 < p) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, B * (n:ℝ)^(-p) ≤ η / √(log n) := by
  filter_upwards [eventually_log_le (1/2) hp (show 0 < η / (B+1) by positivity),
    eventually_gt_atTop 1] with n h₁ h₂
  have hn : (1:ℝ) < n := by exact_mod_cast h₂
  have hn₀ : (0:ℝ) < n := by linarith
  rw [← sqrt_eq_rpow] at h₁
  rw [le_div_iff₀ (sqrt_pos.mpr (log_pos hn))]
  calc _ ≤ B * (n:ℝ)^(-p) * (η / (B+1) * (n:ℝ)^p) := by gcongr
    _ = B / (B+1) * η * ((n:ℝ)^(-p) * (n:ℝ)^p) := by ring
    _ = B / (B+1) * η := by rw [← rpow_add hn₀]; simp
    _ ≤ 1*η := by gcongr; rw [div_le_one (by linarith)]; linarith
    _ = _ := one_mul _

private theorem spread_at {h a R : ℝ} (D : LineSpline.Dens U f v C)
    (hh : 0 < h) (ha : Aligned U a) (hR : 0 < R) :
    Shift.spread a f h ≤ 2 * (h * √(2 * R) * √(∫ x, v x ^ 2) + ∫ x in {x | R < |x|}, f x) := by
  rcases ha with rfl | rfl
  · exact LineSpline.spread_tail D hh hR
  · exact Shift.spread_tail a D hh hR

theorem spread_bound (D : LineSpline.Dens U f v C) (hc : 0 < c)
    (hl : LogMoment f (1/2)) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {h a : ℝ}, 0 < h → Aligned U a →
      |1/h-lineCount v n| ≤ lineCount v n / 2 → Shift.spread a f h ≤ η / √(log n) := by
  have hA := D.energy_pos
  let k := 2 * ((slopeEnergy (LineSpline.pr v) / 6) ^ (1/3 : ℝ))⁻¹
  have hk : 0 < k := by unfold k; positivity
  filter_upwards [nums D hc, below_log (B := 2*(k*√2*√(∫ x, v x ^ 2))) (by positivity)
    (by norm_num : (0:ℝ) < 1/6) (half_pos hη),
    (tendsto_natCast_rpow (by norm_num : (0:ℝ) < 1/3)).eventually
      (tail_small D hl (show 0 < η/8 by positivity)), eventually_gt_atTop 1]
    with n O h1 h2 h3 h a hh ha hm
  have hmi := near_ord O hh hm
  have hn : (1:ℝ) < n := by exact_mod_cast h3
  have hn0 : (0:ℝ) < n := by linarith
  refine (spread_at D hh ha (R := (n:ℝ) ^ (1 / 3 : ℝ)) (by positivity)).trans ?_
  have hsl := sqrt_pos.mpr (log_pos hn)
  have e1 : √(log ((n:ℝ) ^ (1 / 3 : ℝ))) ≥ √(log n) / 2 := by
    rw [log_rpow hn0]
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, sq_sqrt (log_pos hn).le]
    linarith [log_pos hn]
  have e2 : η / 8 / √(log ((n:ℝ) ^ (1 / 3 : ℝ))) ≤ η / 4 / √(log n) := by
    calc _ ≤ η / 8 / (√(log n) / 2) := by gcongr
      _ = _ := by field_simp; ring
  have e3 : h * √(2 * (n:ℝ) ^ (1 / 3 : ℝ)) ≤ k * √2 * (n:ℝ) ^ (-(1 / 6) : ℝ) := by
    rw [sqrt_mul (by norm_num), sqrt_eq_rpow ((n:ℝ) ^ _), ← rpow_mul hn0.le]
    calc _ ≤ k * (n:ℝ) ^ (-(1 / 3) : ℝ) * (√2 * (n:ℝ) ^ (1 / 3 * (1 / 2) : ℝ)) := by
          gcongr; exact hmi.2
      _ = k * √2 * ((n:ℝ) ^ (-(1 / 3) : ℝ) * (n:ℝ) ^ (1 / 3 * (1 / 2) : ℝ)) := by ring
      _ = _ := by rw [← rpow_add hn0]; norm_num
  have e4 := mul_le_mul_of_nonneg_right e3 (sqrt_nonneg (∫ x, v x ^ 2))
  have e5 : η / √(log n) = η / 2 / √(log n) + 2 * (η / 4 / √(log n)) := by ring
  rw [e5]
  linarith [h2.trans e2]

private theorem power_piece (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(5/6+1/200):ℝ) + 2*(5*(n:ℝ)^(-(17/20):ℝ)) ≤
      η*((n:ℝ)^(-(5/6):ℝ)/√(log n)) := by
  filter_upwards [below_log (by norm_num : (0:ℝ) ≤ 11)
    (by norm_num : (0:ℝ) < 1/200) hη, eventually_ge_atTop 1] with n hl hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have h : (n:ℝ)^(-(17/20):ℝ) ≤ (n:ℝ)^(-(5/6+1/200):ℝ) :=
    rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  calc _ ≤ 11*(n:ℝ)^(-(5/6+1/200):ℝ) := by linarith
    _ = 11*(n:ℝ)^(-(1/200):ℝ)*(n:ℝ)^(-(5/6):ℝ) := by
      rw [mul_assoc, ← rpow_add hn₀]; norm_num
    _ ≤ η/√(log n)*(n:ℝ)^(-(5/6):ℝ) := by gcongr
    _ = _ := by ring

/-- The error is negligible on the spacing scale uniformly over the
localized grids with small wave coefficient. -/
theorem exc_sharp (D : LineSpline.Dens U f v C) (hc : 0 < c)
    (hl : LogMoment f (1/2)) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {g d : ℝ → ℝ} {h a : ℝ},
      Err U (gap4 c n) f v g d → nrm d ≤ (n:ℝ)^(-(1/8) + 1/200 : ℝ) →
      0 < h → allowed n h → Aligned U a →
      |1/h - lineCount v n| ≤ lineCount v n ^ (3/4+1/20:ℝ) →
      |wave v (gap4 c n) (1/h) (a/h)| ≤ thr C c * (n:ℝ)^(-(1/6+1/100):ℝ) → ∀ r : ℝ,
      |r| ≤ 5*(n:ℝ)^(-(17/20):ℝ) + 7*h/(gap4 c n)^2/n * Shift.spread a f h →
      |exc f v d c (fun x => g x - f x) n h a r| ≤ η*((n:ℝ)^(-(5/6):ℝ)/√(log n)) := by
  have hA := D.energy_pos
  let k := 2 * ((slopeEnergy (LineSpline.pr v)/6) ^ (1/3:ℝ))⁻¹
  let B := 7 * k * c⁻¹^2
  have hB : 0 < B := by unfold B k; positivity
  filter_upwards [nums D hc, window_half hA, exc_rate D hc, power_piece (half_pos hη),
    spread_bound D hc hl (show 0 < η/(4*B) by positivity)]
    with n O hw he hp hs g d h a E hd hh hi ha hnr hv r hr
  have hn : (0:ℝ) < n := by exact_mod_cast O.one
  have hnr' := hnr.trans hw
  have h₁ : 7*h/(gap4 c n)^2/n ≤ B*(n:ℝ)^(-(5/6):ℝ) := by
    rw [show (-(5/6):ℝ) = -(1/3)-1/2 by norm_num]
    exact (diag_ord O (near_ord O hh hnr')).2
  have h₂ := hs hh ha hnr'
  have h₃ : 0 ≤ Shift.spread a f h := integral_nonneg fun _ => abs_nonneg _
  have h₄ : 2*(7*h/(gap4 c n)^2/n * Shift.spread a f h) ≤
      η/2*((n:ℝ)^(-(5/6):ℝ)/√(log n)) := by
    calc _ ≤ 2*(B*(n:ℝ)^(-(5/6):ℝ) * (η/(4*B)/√(log n))) := by gcongr
      _ = _ := by
        rw [div_eq_mul_inv _ (√(log n)), div_eq_mul_inv _ (√(log n))]
        field_simp
        ring
  linarith only [he E hd hh hi ha hnr hv r, hr, hp, h₄]

end OracleCount.RegularSecond.Continuous
