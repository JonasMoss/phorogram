module

public import RegularSecond.Noise.Frame
public import RegularSecond.Noise.Equidist

/-! # Two grids with different numbers of bins: one point

For x in the bin $[p/m,(p+1)/m)$ the part of that bin outside the bin of x in the other grid has
length at least $(\theta(1-\theta)-|1-m/m'|)/m$, θ the fractional part of $(m'-m)x$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap

variable {f : ℝ → ℝ} {F : ℝ} {m m' : ℕ}

/-- x and y are in the same of m bins. -/
def same (m : ℕ) (x y : ℝ) : ℝ := if ⌊(m:ℝ) * x⌋₊ = ⌊(m:ℝ) * y⌋₊ then 1 else 0

theorem ker_loss (m : ℕ) (x y : ℝ) : Noise.ker 0 lossWeights m x y = same m x y := by
  unfold Noise.ker same Noise.coef
  split_ifs with h
  · simp [lagTotal, lossWeights]
  · rw [lossWeights, ite_eq_right (by simp only [Noise.lag]; omega)]

theorem same_nonneg (m : ℕ) (x y : ℝ) : 0 ≤ same m x y := by unfold same; split_ifs <;> norm_num
theorem same_le (m : ℕ) (x y : ℝ) : same m x y ≤ 1 := by unfold same; split_ifs <;> norm_num

theorem measurable_same (m : ℕ) : Measurable fun z : ℝ × ℝ => same m z.1 z.2 := by
  unfold same
  have h1 : Measurable fun z : ℝ × ℝ => ⌊(m:ℝ) * z.1⌋₊ :=
    Nat.measurable_floor.comp (measurable_fst.const_mul _)
  have h2 : Measurable fun z : ℝ × ℝ => ⌊(m:ℝ) * z.2⌋₊ :=
    Nat.measurable_floor.comp (measurable_snd.const_mul _)
  exact Measurable.ite (measurableSet_eq_fun h1 h2) measurable_const measurable_const

/-- The tent dominates a parabola, and a parabola is seldom small. -/
theorem parabola {k : ℕ} (hk : 0 < k) (θ : ℝ) :
    1 / (4 * k) - 1 / (4 * k) * (2 * θ - 1) ^ (2 * k) ≤ θ * (1 - θ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h := one_add_mul_le_pow (a := (2 * θ - 1) ^ 2 - 1) (by nlinarith [sq_nonneg (2 * θ - 1)]) k
  rw [add_sub_cancel, ← pow_mul] at h
  have h2 : 1 / (4 * (k:ℝ)) * (1 + k * ((2 * θ - 1) ^ 2 - 1)) ≤
      1 / (4 * k) * (2 * θ - 1) ^ (2 * k) := by gcongr
  have h3 : 1 / (4 * (k:ℝ)) * (1 + k * ((2 * θ - 1) ^ 2 - 1)) = 1 / (4 * k) - θ * (1 - θ) := by
    field_simp; ring
  linarith

theorem parabola_integral (k : ℕ) : ∫ x in (0:ℝ)..1, (2 * x - 1) ^ (2 * k) = 1 / (2 * k + 1) := by
  have h := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun x : ℝ => x ^ (2 * k)) (c := 2) two_ne_zero 1
  rw [h, integral_pow]
  have : Odd (2 * k + 1) := ⟨k, rfl⟩
  norm_num [this.neg_one_pow]
  field_simp

/-- The two phases differ by at least the distance of $(m'-m)x$ to the integers. -/
theorem phase_dist (a b : ℝ) :
    Int.fract (b - a) * (1 - Int.fract (b - a)) ≤ |Int.fract a - Int.fract b| := by
  have a1 := Int.fract_nonneg a
  have a2 := Int.fract_lt_one a
  have b1 := Int.fract_nonneg b
  have b2 := Int.fract_lt_one b
  have c1 := Int.fract_nonneg (b - a)
  have c2 := Int.fract_lt_one (b - a)
  have e : b - a = Int.fract b - Int.fract a + ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) := by
    push_cast; linarith [Int.fract_add_floor a, Int.fract_add_floor b]
  rcases le_or_gt (Int.fract a) (Int.fract b) with h | h
  · have : Int.fract (b - a) = Int.fract b - Int.fract a := by
      rw [e, Int.fract_add_intCast]; exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [abs_sub_comm, abs_of_nonneg (by linarith), ← this]
    nlinarith
  · have : Int.fract (b - a) = Int.fract b - Int.fract a + 1 := by
      rw [e, Int.fract_add_intCast, ← Int.fract_add_one]
      exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [abs_of_pos (by linarith)]
    nlinarith

/-- An interval in the bin of x that misses the bin of x in the other grid. -/
theorem exists_piece (hm : 0 < m) (hm' : 0 < m') {x : ℝ} (hx : 0 ≤ x) : ∃ b c : ℝ,
    (∀ y ∈ Ioo b c, |y - x| < 1 / m ∧ ⌊(m:ℝ) * x⌋₊ = ⌊(m:ℝ) * y⌋₊ ∧ ⌊(m':ℝ) * x⌋₊ ≠ ⌊(m':ℝ) * y⌋₊) ∧
    |Int.fract (m * x) - Int.fract (m' * x)| - |1 - (m:ℝ) / m'| ≤ m * (c - b) := by
  have h1 : (0:ℝ) < m := by exact_mod_cast hm
  have h2 : (0:ℝ) < m' := by exact_mod_cast hm'
  set φ := Int.fract ((m:ℝ) * x) with hφ
  set φ' := Int.fract ((m':ℝ) * x) with hφ'
  have a1 : 0 ≤ φ := Int.fract_nonneg _
  have a2 : φ < 1 := Int.fract_lt_one _
  have b1 : 0 ≤ φ' := Int.fract_nonneg _
  have b2 : φ' < 1 := Int.fract_lt_one _
  set p := ⌊(m:ℝ) * x⌋₊ with hp
  set p' := ⌊(m':ℝ) * x⌋₊ with hp'
  have e1 : (m:ℝ) * x = p + φ := by
    rw [hφ, hp, natCast_floor_eq_intCast_floor (by positivity)]; exact (Int.floor_add_fract _).symm
  have e2 : (m':ℝ) * x = p' + φ' := by
    rw [hφ', hp', natCast_floor_eq_intCast_floor (by positivity)]; exact (Int.floor_add_fract _).symm
  have r1 := le_abs_self (1 - (m:ℝ) / m')
  have r2 := neg_abs_le (1 - (m:ℝ) / m')
  have r3 := abs_nonneg (1 - (m:ℝ) / m')
  have q (y : ℝ) (k : ℕ) (j : ℕ) (hk : (0:ℝ) < k) (h1 : (j:ℝ) < k * y) (h2 : k * y < j + 1) :
      j = ⌊(k:ℝ) * y⌋₊ :=
    ((Nat.floor_eq_iff ((Nat.cast_nonneg j).trans h1.le)).2 ⟨h1.le, h2⟩).symm
  rcases le_total φ' φ with h | h
  · refine ⟨p / m, p' / m', fun y hy => ?_, ?_⟩
    · obtain ⟨y1, y2⟩ := hy
      rw [div_lt_iff₀ h1] at y1
      rw [lt_div_iff₀ h2] at y2
      have y3 : y < x := lt_of_mul_lt_mul_left (by linarith : (m':ℝ) * y < m' * x) h2.le
      have y4 : (m:ℝ) * y < m * x := by gcongr
      refine ⟨?_, q y m p h1 (by linarith) (by linarith), fun he => ?_⟩
      · rw [abs_sub_comm, abs_of_pos (by linarith), lt_div_iff₀ h1]; linarith
      · rcases lt_or_ge ((m':ℝ) * y) 0 with h0 | h0
        · have := q y m p h1 (by linarith) (by linarith)
          nlinarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
        · have := Nat.floor_le h0
          rw [← he] at this
          linarith
    · rw [abs_of_nonneg (by linarith)]
      have : (m:ℝ) * (p' / m' - p / m) = φ - m / m' * φ' := by
        have e3 : (p':ℝ) = m' * x - φ' := by linarith
        have e4 : (p:ℝ) = m * x - φ := by linarith
        rw [e3, e4]; field_simp; ring
      rw [this]; nlinarith
  · refine ⟨(p' + 1) / m', (p + 1) / m, fun y hy => ?_, ?_⟩
    · obtain ⟨y1, y2⟩ := hy
      rw [div_lt_iff₀ h2] at y1
      rw [lt_div_iff₀ h1] at y2
      have y3 : x < y := lt_of_mul_lt_mul_left (by linarith : (m':ℝ) * x < m' * y) h2.le
      have y4 : (m:ℝ) * x < m * y := by gcongr
      refine ⟨?_, q y m p h1 (by linarith) (by linarith), fun he => ?_⟩
      · rw [abs_of_pos (by linarith), lt_div_iff₀ h1]; linarith
      · have := Nat.lt_floor_add_one ((m':ℝ) * y)
        rw [← he] at this
        linarith
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have : (m:ℝ) * ((p + 1) / m - (p' + 1) / m') = (1 - φ) - m / m' * (1 - φ') := by
        have e3 : (p':ℝ) = m' * x - φ' := by linarith
        have e4 : (p:ℝ) = m * x - φ := by linarith
        rw [e3, e4]; field_simp; ring
      rw [this]; nlinarith

end OracleCount.RegularSecond.Gap
