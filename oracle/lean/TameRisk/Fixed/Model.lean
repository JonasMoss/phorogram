module

public import TameRisk.Fixed.Mix

/-! # Equal bins at a point with a slope

With slope d and height b, bins of width w have the cost d² w²/12 + b/w per unit length. This is at least
c₀ (b|d|)^(2/3) (`line_low`), and equal bins reach this in long blocks (`eqLim_tendsto`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TameRisk.Fixed
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule RoughRisk SquareRisk SquareRisk.Block

variable {f : ℝ → ℝ} {b d w x : ℝ} {T m : ℕ}

theorem fixedC_nonneg : 0 ≤ fixedC := Real.rpow_nonneg (by norm_num) _

theorem rate_cube (hb : 0 ≤ b) (d : ℝ) :
    (fixedC * (b*|d|)^(2/3:ℝ))^3 = 9/16 * (b^2*d^2) := by
  have e (y : ℝ) (hy : 0 ≤ y) : (y^(2/3:ℝ))^3 = y^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, ← Real.rpow_natCast]; norm_num
  rw [mul_pow, fixedC, e _ (by norm_num), e _ (by positivity), mul_pow, sq_abs]; norm_num

/-- **The cost of a bin on a line.** -/
theorem line_low (hb : 0 ≤ b) (hw : 0 < w) (d : ℝ) :
    fixedC * (b*|d|)^(2/3:ℝ) ≤ d^2*w^2/12 + b/w := by
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  rw [rate_cube hb]
  have hA : 0 ≤ d^2*w^2/12 := by positivity
  have hB : 0 ≤ b/w := by positivity
  have e : b^2*d^2 = 12 * ((d^2*w^2/12) * (b/w)^2) := by field_simp
  rw [e]
  nlinarith [mul_nonneg (add_nonneg hA (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hB))
    (sq_nonneg (d^2*w^2/12 - b/w/2))]

/-- The limit of the cost of m equal bins. -/
def eqOne (d b : ℝ) (T m : ℕ) : ℝ := m * (d^2 * ((T:ℝ)/m)^3/12 + b)

/-- The limit of `eqRisk`. -/
def eqLim (d b : ℝ) (T M : ℕ) : ℝ :=
  (Finset.range (M+1)).inf' Finset.nonempty_range_add_one fun m => eqOne d b T (m+1)

theorem eqLim_continuous (T M : ℕ) : Continuous fun p : ℝ × ℝ => eqLim p.1 p.2 T M := by
  unfold eqLim eqOne
  exact Continuous.finset_inf'_apply _ fun m _ => by fun_prop

theorem eqLim_nonneg (hb : 0 ≤ b) (d : ℝ) (T M : ℕ) : 0 ≤ eqLim d b T M :=
  (Finset.le_inf'_iff _ _).mpr fun m _ => by unfold eqOne; positivity

theorem eqOne_div (hT : 0 < T) (hm : 0 < m) :
    eqOne d b T m / T = d^2*((T:ℝ)/m)^2/12 + b/((T:ℝ)/m) := by
  have : (0:ℝ) < T := by exact_mod_cast hT
  have : (0:ℝ) < m := by exact_mod_cast hm
  rw [eqOne]; field_simp

/-- **Equal bins in long blocks** have the cost of the best width. -/
theorem eqLim_tendsto (hb : 0 < b) (d : ℝ) :
    Tendsto (fun q : ℕ => eqLim d b q (q^2) / q) atTop (𝓝 (fixedC * (b*|d|)^(2/3:ℝ))) := by
  have hlow : ∀ᶠ q : ℕ in atTop, fixedC * (b*|d|)^(2/3:ℝ) ≤ eqLim d b q (q^2) / q := by
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (q^2+1))
      Finset.nonempty_range_add_one fun m => eqOne d b q (m+1)
    rw [eqLim, hm, eqOne_div hq m.succ_pos]
    exact line_low hb.le (by positivity) d
  have hup (m : ℕ → ℕ) (h1 : ∀ᶠ q in atTop, 0 < m q ∧ m q ≤ q^2+1)
      (h2 : Tendsto (fun q : ℕ => eqOne d b q (m q) / q) atTop (𝓝 (fixedC * (b*|d|)^(2/3:ℝ)))) :
      Tendsto (fun q : ℕ => eqLim d b q (q^2) / q) atTop (𝓝 (fixedC * (b*|d|)^(2/3:ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 hlow ?_
    filter_upwards [h1] with q ⟨a, c⟩
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q)
    have h3 := Finset.inf'_le (fun m => eqOne d b q (m+1))
      (Finset.mem_range.mpr (by omega : m q - 1 < q^2+1))
    rwa [Nat.sub_add_cancel a] at h3
  rcases eq_or_ne d 0 with rfl | hd
  · refine hup (fun _ => 1) (Eventually.of_forall fun q => ⟨one_pos, by omega⟩) ?_
    simp only [abs_zero, mul_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero]
    simpa [eqOne] using tendsto_const_div_atTop_nhds_zero_nat b
  have hd2 : 0 < d^2 := by positivity
  let w := (6*b/d^2)^(1/3:ℝ)
  have hw : 0 < w := by positivity
  have hw3 : w^3 = 6*b/d^2 := by
    simp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hval : fixedC * (b*|d|)^(2/3:ℝ) = d^2*w^2/12 + b/w := by
    refine (pow_left_inj₀ (mul_nonneg fixedC_nonneg (by positivity)) (by positivity)
      three_ne_zero).mp ?_
    have e : d^2*w^2/12 + b/w = 3*b/(2*w) := by
      have : d^2*w^3 = 6*b := by rw [hw3]; field_simp
      field_simp; linear_combination 2*this
    rw [rate_cube hb.le, e, div_pow, mul_pow 2, hw3]; field_simp; ring
  have hc : Tendsto (fun q : ℕ => (⌈1/w*(q:ℝ)⌉₊:ℝ)/q) atTop (𝓝 (1/w)) :=
    (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (a := 1/w) (by positivity)).comp
      tendsto_natCast_atTop_atTop
  have hc' := hc.inv₀ (by positivity)
  refine hup (fun q => ⌈1/w*(q:ℝ)⌉₊) ?_ ?_
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/w),
      eventually_gt_atTop 0] with q h1 hq
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    refine ⟨Nat.ceil_pos.mpr (by positivity), (Nat.ceil_le.mpr ?_).trans (Nat.le_succ _)⟩
    push_cast; rw [pow_two]; gcongr
  · rw [hval]
    have h3 := (((hc'.pow 2).const_mul (d^2)).div_const 12).add (hc.const_mul b)
    rw [one_div, inv_inv, ← one_div, mul_one_div] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    rw [eqOne_div hq (Nat.ceil_pos.mpr (by positivity)), inv_div, div_div_eq_mul_div]
    ring

/-- **The cost of m equal bins** in the block of x. -/
theorem eqCost_tendsto (h : LDens f) (hT : 0 < T) (hm : 0 < m) (hx : 0 ≤ x) (hd : SlopeAt f x d) :
    Tendsto (fun n : ℕ => eqCost f n (blocks T n) ⌊(blocks T n:ℝ)*x⌋₊ m) atTop
      (𝓝 (eqOne d (f x) T m)) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have e (N J i : ℕ) : node N (T*m) J (T*i) = node N m J i := by
    simp only [node]; push_cast
    rw [show (N:ℝ)*(T*m) = T*(N*m) by ring, mul_div_mul_left _ _ hT'.ne']
  have h1 : eqOne d (f x) T m =
      ∑ i ∈ Finset.range m, (d^2 * ((T:ℝ)/m)^3/12 + f x) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, eqOne]
  rw [h1]
  refine tendsto_finsetSum _ fun i hi => ?_
  have h2 : T*i < T*(i+1) := Nat.mul_lt_mul_of_pos_left i.lt_succ_self hT
  have h3 : T*(i+1) ≤ T*m := Nat.mul_le_mul_left T (Finset.mem_range.mp hi)
  have h4 := (slope_bias h hT hm hx hd h2 h3).add (cell_means h hT hm hx hd h2 h3)
  simp only [e] at h4
  have e1 : d^2 * ((T:ℝ)/m)^3/12 + f x =
      d^2 * ((((T*(i+1):ℕ):ℝ) - ((T*i:ℕ):ℝ)) * (1/m))^3 / 12 + f x := by push_cast; ring
  rw [e1]; exact h4

/-- **The best equal bins** in the block of x. -/
theorem eqRisk_tendsto (h : LDens f) (hT : 0 < T) (M : ℕ) (hx : 0 ≤ x) (hd : SlopeAt f x d) :
    Tendsto (fun n : ℕ => eqRisk f n (blocks T n) M ⌊(blocks T n:ℝ)*x⌋₊) atTop
      (𝓝 (eqLim d (f x) T M)) := by
  unfold eqRisk eqLim
  exact Tendsto.finset_inf'_nhds_apply _ fun m _ => eqCost_tendsto h hT m.succ_pos hx hd

end OracleCount.TameRisk.Fixed
