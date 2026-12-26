module

public import RegularSecond.Noise.Interface
public import RegularSecond.Noise.Equidist

/-! # The kernel of the quadratic part near the diagonal

The variances and covariances are integrals of products of two kernels, `quadJ`. With y = x + t/m the
strip has fixed width, and for fixed t the integrand depends on x through the two phases. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {K : ℕ} {a : ℕ → ℝ}

/-- A bound for the coefficients. -/
def coefB (K : ℕ) (a : ℕ → ℝ) : ℝ := 4 * ∑ l ∈ Finset.range (K + 1), |a l|

theorem coefB_nonneg (K : ℕ) (a : ℕ → ℝ) : 0 ≤ coefB K a :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem weight_le (ha : ∀ l, K < l → a l = 0) (l : ℕ) : |a l| ≤ coefB K a := by
  have h0 : 0 ≤ ∑ l ∈ Finset.range (K + 1), |a l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases h : K < l
  · rw [ha l h, abs_zero]; exact coefB_nonneg K a
  · have := Finset.single_le_sum (f := fun l => |a l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : l < K + 1))
    unfold coefB; linarith

theorem sum_range_split (K : ℕ) (g : ℕ → ℝ) :
    ∑ l ∈ Finset.range (K + 1), g l = g 0 + ∑ l ∈ Finset.Icc 1 K, g l := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  congr 1

theorem coef_le (ha : ∀ l, K < l → a l = 0) (m i j : ℕ) : |coef K a m i j| ≤ coefB K a := by
  unfold coef
  split_ifs with h
  · have h1 : |∑ l ∈ Finset.Icc 1 K, a l * ((if i + l < m then 1 else 0) + if l ≤ i then 1 else 0)| ≤
        2 * ∑ l ∈ Finset.Icc 1 K, |a l| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      split_ifs <;> norm_num
    have h2 : |lagTotal K a| ≤ |a 0| + 2 * ∑ l ∈ Finset.Icc 1 K, |a l| := by
      unfold lagTotal
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    rw [coefB, sum_range_split]
    have := abs_sub (lagTotal K a) (∑ l ∈ Finset.Icc 1 K, a l *
      ((if i + l < m then 1 else 0) + if l ≤ i then 1 else 0))
    linarith [abs_nonneg (a 0)]
  · exact weight_le ha _

theorem coef_mid {m i : ℕ} (h1 : K ≤ i) (h2 : i + K < m) (j : ℕ) :
    coef K a m i j = a (lag i j) := by
  unfold coef
  split_ifs with h
  · subst h
    have : ∑ l ∈ Finset.Icc 1 K, a l * ((if i + l < m then 1 else 0) + if l ≤ i then 1 else 0) =
        2 * ∑ l ∈ Finset.Icc 1 K, a l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_Icc] at hl
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]; ring
    rw [this, lagTotal]; simp [lag]
  · rfl

theorem coef_far (ha : ∀ l, K < l → a l = 0) {m i j : ℕ} (h : K < lag i j) : coef K a m i j = 0 := by
  unfold coef
  rw [ite_eq_right (by rintro rfl; simp [lag] at h)]
  exact ha _ h

/-- The kernel. -/
def ker (K : ℕ) (a : ℕ → ℝ) (m : ℕ) (x y : ℝ) : ℝ := coef K a m ⌊m * x⌋₊ ⌊m * y⌋₊

/-- The weight as a function of the phase, for y = x + t/m. -/
def phase (a : ℕ → ℝ) (t θ : ℝ) : ℝ := a ⌊θ + t⌋.natAbs

theorem ker_measurable (K : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    Measurable fun z : ℝ × ℝ => ker K a m z.1 z.2 := by
  have h : Measurable fun z : ℕ × ℕ => coef K a m z.1 z.2 := measurable_of_countable _
  exact h.comp ((Nat.measurable_floor.comp (measurable_fst.const_mul _)).prodMk
    (Nat.measurable_floor.comp (measurable_snd.const_mul _)))

theorem phase_measurable (a : ℕ → ℝ) : Measurable fun z : ℝ × ℝ => phase a z.1 z.2 :=
  (measurable_of_countable fun k : ℤ => a k.natAbs).comp
    (Int.measurable_floor.comp (measurable_snd.add measurable_fst))

theorem ker_far (ha : ∀ l, K < l → a l = 0) {m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (K:ℝ) + 1 ≤ m * |y - x|) : ker K a m x y = 0 := by
  refine coef_far ha ?_
  have h1 := Nat.floor_le (mul_nonneg m.cast_nonneg hx : (0:ℝ) ≤ m * x)
  have h2 := Nat.lt_floor_add_one ((m:ℝ) * x)
  have h3 := Nat.floor_le (mul_nonneg m.cast_nonneg hy : (0:ℝ) ≤ m * y)
  have h4 := Nat.lt_floor_add_one ((m:ℝ) * y)
  set i := ⌊(m:ℝ) * x⌋₊
  set j := ⌊(m:ℝ) * y⌋₊
  have h5 : (K:ℝ) < |(i:ℝ) - j| := by
    rcases abs_cases (y - x) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h
    · rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have h6 : (lag i j : ℝ) = |(i:ℝ) - j| := by simp [lag, Nat.cast_natAbs]
  exact_mod_cast h6 ▸ h5

/-- Away from the ends the kernel is the phase function. -/
theorem ker_eq_phase {m : ℕ} {x s : ℝ} (hx : (K:ℝ) ≤ m * x) (hx' : m * x + K < m)
    (hs : 0 ≤ m * x + s) {y : ℝ} (hy : m * y = m * x + s) :
    ker K a m x y = phase a s (Int.fract (m * x)) := by
  have h0 : (0:ℝ) ≤ m * x := K.cast_nonneg.trans hx
  have h1 := Nat.floor_le h0
  rw [ker, coef_mid (Nat.le_floor hx) (by
    have : ((⌊(m:ℝ) * x⌋₊ + K : ℕ) : ℝ) < m := by push_cast; linarith
    exact_mod_cast this), phase, hy, lag]
  have e1 : ((⌊(m:ℝ) * x⌋₊ : ℕ) : ℤ) = ⌊(m:ℝ) * x⌋ := Int.natCast_floor_eq_floor h0
  have e2 : ((⌊(m:ℝ) * x + s⌋₊ : ℕ) : ℤ) = ⌊(m:ℝ) * x + s⌋ := Int.natCast_floor_eq_floor hs
  have e3 : Int.fract ((m:ℝ) * x) + s = m * x + s - (⌊(m:ℝ) * x⌋ : ℤ) := by
    rw [Int.fract]; ring
  rw [e1, e2, e3, Int.floor_sub_intCast, ← Int.natAbs_neg, neg_sub]

end OracleCount.RegularSecond.Noise
