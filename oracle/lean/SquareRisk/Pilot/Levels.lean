module

public import SquareRisk.Pilot.Detail

/-! # Sums over dyadic parts as integrals over the levels

`tr_levels`: the sum of e over the parts of d levels is the sum over the levels j of the integral of
2^j e(I), where I is the part of x at level j. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
variable {j d : ℕ} {k : ℤ} {x : ℝ}

/-- The left end of the k-th part of level j. -/
def left (j : ℕ) (k : ℤ) : ℝ := k / 2 ^ j

/-- The k-th part of level j. -/
def part (j : ℕ) (k : ℤ) : Set ℝ := Ioc (left j k) (left j k + (1/2) ^ j)

theorem left_succ (j : ℕ) (k : ℤ) : left (j+1) (2*k) = left j k ∧
    left (j+1) (2*k+1) = left j k + (1/2) ^ j / 2 := by
  unfold left
  rw [pow_succ, one_div_pow]
  constructor
  · push_cast; field_simp
  · push_cast; field_simp

theorem half_pow (j : ℕ) : (1/2:ℝ) ^ j / 2 = (1/2) ^ (j+1) := by rw [pow_succ]; ring

theorem lo_part (hx : x ∈ part j k) : lo j x = left j k := by
  obtain ⟨h1, h2⟩ := hx
  have hp : (0:ℝ) < 2 ^ j := by positivity
  have e : ⌈2 ^ j * x⌉ = k + 1 := by
    rw [Int.ceil_eq_iff]
    unfold left at h1 h2
    rw [div_lt_iff₀ hp] at h1
    rw [one_div_pow, ← add_div, le_div_iff₀ hp] at h2
    push_cast
    constructor <;> linarith
  rw [lo, left, e]; push_cast; ring

/-- Functions of the left end are measurable. -/
theorem lo_meas {α : Type*} [MeasurableSpace α] (g : ℝ → α) (j : ℕ) :
    Measurable fun x => g (lo j x) := by
  have h1 : Measurable fun n : ℤ => g (((n:ℝ) - 1) / 2 ^ j) := measurable_from_top
  exact h1.comp (Int.measurable_ceil.comp (measurable_const_mul _))

theorem part_split (j : ℕ) (k : ℤ) : part j k = part (j+1) (2*k) ∪ part (j+1) (2*k+1) ∧
    Disjoint (part (j+1) (2*k)) (part (j+1) (2*k+1)) := by
  obtain ⟨e1, e2⟩ := left_succ j k
  have hp : (0:ℝ) < (1/2) ^ j := by positivity
  unfold part
  rw [e1, e2, ← half_pow]
  constructor
  · rw [Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
    congr 1; ring
  · exact Ioc_disjoint_Ioc_of_le le_rfl

theorem split_lintegral (j : ℕ) (k : ℤ) (g : ℝ → ℝ≥0∞) : ∫⁻ x in part j k, g x =
    (∫⁻ x in part (j+1) (2*k), g x) + ∫⁻ x in part (j+1) (2*k+1), g x := by
  obtain ⟨e1, e2⟩ := part_split j k
  rw [e1, lintegral_union (show MeasurableSet (part _ _) from measurableSet_Ioc) e2]

/-- One part. -/
theorem part_lintegral (j : ℕ) (k : ℤ) (e : ℝ → ℝ → ℝ≥0∞) :
    ∫⁻ x in part j k, ENNReal.ofReal (2 ^ j) * e (lo j x) ((1/2) ^ j) =
      e (left j k) ((1/2) ^ j) := by
  have h1 : ∫⁻ x in part j k, ENNReal.ofReal (2 ^ j) * e (lo j x) ((1/2) ^ j) =
      ∫⁻ _ in part j k, ENNReal.ofReal (2 ^ j) * e (left j k) ((1/2) ^ j) :=
    setLIntegral_congr_fun measurableSet_Ioc fun x hx => by simp only [lo_part hx]
  rw [h1, setLIntegral_const, part, Real.volume_Ioc, add_sub_cancel_left, mul_right_comm,
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  norm_num

/-- **Sums over the parts are integrals over the levels.** -/
theorem tr_levels (e b : ℝ → ℝ → ℝ≥0∞) : ∀ (d j : ℕ) (k : ℤ),
    tr e b d (left j k) ((1/2) ^ j) = (∑ i ∈ Finset.range d, ∫⁻ x in part j k,
      ENNReal.ofReal (2 ^ (j+i)) * e (lo (j+i) x) ((1/2) ^ (j+i))) +
      ∫⁻ x in part j k, ENNReal.ofReal (2 ^ (j+d)) * b (lo (j+d) x) ((1/2) ^ (j+d))
  | 0, j, k => by simp only [tr, Finset.range_zero, Finset.sum_empty, zero_add, add_zero,
      part_lintegral]
  | d+1, j, k => by
      obtain ⟨e1, e2⟩ := left_succ j k
      have i1 := tr_levels e b d (j+1) (2*k)
      have i2 := tr_levels e b d (j+1) (2*k+1)
      rw [e1] at i1
      rw [e2, half_pow] at i2
      have h : ∀ i, j + 1 + i = j + (i + 1) := fun i => by ring
      simp only [h] at i1 i2
      rw [tr, half_pow, i1, i2, Finset.sum_range_succ', add_zero,
        part_lintegral]
      simp only [split_lintegral j k, Finset.sum_add_distrib]
      ring

/-- The same on (0,1]. -/
theorem tr_unit (e b : ℝ → ℝ → ℝ≥0∞) (d : ℕ) : tr e b d 0 1 =
    (∑ i ∈ Finset.range d, ∫⁻ x, ENNReal.ofReal (2 ^ i) * e (lo i x) ((1/2) ^ i)
      ∂GeneralPilot.unitVol) +
      ∫⁻ x, ENNReal.ofReal (2 ^ d) * b (lo d x) ((1/2) ^ d) ∂GeneralPilot.unitVol := by
  have := tr_levels e b d 0 0
  simpa [left, part, GeneralPilot.unitVol] using this

/-- An additive function: its sum over the last level is its value on the whole. -/
theorem tr_add {b : ℝ → ℝ → ℝ≥0∞} (hb : ∀ a w, 0 ≤ a → 0 < w → a + w ≤ 1 →
    b a (w/2) + b (a + w/2) (w/2) = b a w) : ∀ (d : ℕ) {a w : ℝ}, 0 ≤ a → 0 < w → a + w ≤ 1 →
      tr (fun _ _ => 0) b d a w = b a w
  | 0, _, _, _, _, _ => rfl
  | d+1, a, w, ha, hw, h1 => by
      rw [tr, tr_add hb d ha (half_pos hw) (by linarith),
        tr_add hb d (by linarith) (half_pos hw) (by linarith), zero_add, hb a w ha hw h1]

/-- The level d of an additive function. -/
theorem level_add {b : ℝ → ℝ → ℝ≥0∞} (hb : ∀ a w, 0 ≤ a → 0 < w → a + w ≤ 1 →
    b a (w/2) + b (a + w/2) (w/2) = b a w) (d : ℕ) :
    ∫⁻ x, ENNReal.ofReal (2 ^ d) * b (lo d x) ((1/2) ^ d) ∂GeneralPilot.unitVol = b 0 1 := by
  have h1 := tr_unit (fun _ _ => 0) b d
  rw [tr_add hb d le_rfl one_pos (zero_add _).le] at h1
  simpa using h1.symm

end OracleCount.SquareRisk.Pilot
