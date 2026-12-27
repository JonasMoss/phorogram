module

public import FixedBin.Basic
import Mathlib.Tactic

/-! # Exact population margin for the two tied cuts

See oracle/note/fixed-bin/README.md, “An explicit degree-six density”.
Factor the score gap over ℚ(√11). After extracting the two roots with their
multiplicities, the constant coefficient dominates the sum of all other
coefficients in absolute value on the entire interval. -/

noncomputable section
@[expose] public section
namespace OracleCount.FixedBin

private def quotient (z y : ℝ) :=
  (10030075 - 9880000000*z/3267)
  + (120401500 - 118600000000*z/3267) * y^1
  + (1400007525 - 1379060000000*z/3267) * y^2
  + (16000100500 - 15760700000000*z/3267) * y^3
  + (318178940000000*z/3267 - 313418207571242500/970299) * y^4
  + (5293100000000*z/1089 - 157997040100000/9801) * y^5
  + (312050049499000000/970299 - 316790000000000*z/3267) * y^6

private theorem factor (y : ℝ) :
    1 - (1-y^2) * P y ^ 2 = y^4 * (y-1/10)^2 * quotient (Real.sqrt 11) y := by
  unfold P c d quotient
  linear_combination ((y^2-1) * y^8 * ((49400000-395000000*y)/3267)^2) *
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11))

private theorem quotient_bounds {y : ℝ} (hy : |y| ≤ 1) :
    1/25 ≤ quotient (Real.sqrt 11) y ∧ quotient (Real.sqrt 11) y ≤ 5/4 := by
  have lo : 3316624790355399849 / 10^18 ≤ Real.sqrt 11 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hi : Real.sqrt 11 ≤ 3316624790355399850 / 10^18 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have term (n : ℕ) (a : ℝ) (ha : 0 ≤ a) : -a ≤ a*y^n ∧ a*y^n ≤ a := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg ha, abs_pow]
    exact mul_le_of_le_one_right ha (pow_le_one₀ (abs_nonneg _) hy)
  have b₁ := term 1 (120401500 - 118600000000 * Real.sqrt 11/3267) (by linarith)
  have b₂ := term 2 (1400007525 - 1379060000000 * Real.sqrt 11/3267) (by linarith)
  have b₃ := term 3 (16000100500 - 15760700000000 * Real.sqrt 11/3267) (by linarith)
  have b₄ := term 4 (318178940000000 * Real.sqrt 11/3267 - 313418207571242500/970299)
    (by linarith)
  have b₅ := term 5 (5293100000000 * Real.sqrt 11/1089 - 157997040100000/9801) (by linarith)
  have b₆ := term 6 (312050049499000000/970299 - 316790000000000 * Real.sqrt 11/3267)
    (by linarith)
  unfold quotient
  constructor <;> linarith

theorem score_formula {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    M t = 1 + (1-(2*t-1)^2) * P (2*t-1) ^ 2 / 64 := by
  have h : 0 < 1-t := by linarith
  unfold M score F V
  field_simp
  ring

private theorem gap_eq {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    65/64 - M t = quotient (Real.sqrt 11) (2*t-1) * (t-first)^4 * (t-second)^2 := by
  rw [score_formula ht hu]
  unfold first second
  linear_combination factor (2*t-1) / 64

/-- Both roots have their exact orders, uniformly over all interior cuts. -/
theorem gap_bounds_of_interior {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    1/25 * (t-first)^4 * (t-second)^2 ≤ 65/64 - M t ∧
    65/64 - M t ≤ 5/4 * (t-first)^4 * (t-second)^2 := by
  obtain ⟨h₁,h₂⟩ := quotient_bounds (y := 2*t-1) (by rw [abs_le]; constructor <;> linarith)
  rw [gap_eq ht hu]
  constructor <;> gcongr

theorem gap_bounds :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t ∈ cuts,
    A * (t-first)^4 * (t-second)^2 ≤ 65/64 - M t ∧
    65/64 - M t ≤ B * (t-first)^4 * (t-second)^2 := by
  refine ⟨1/25, 5/4, by norm_num, by norm_num, fun t ht => ?_⟩
  exact gap_bounds_of_interior (by linarith [ht.1]) (by linarith [ht.2])

theorem score_le {t : ℝ} (ht : 0 < t) (hu : t < 1) : M t ≤ 65/64 := by
  exact sub_nonneg.mp (le_trans (by positivity) (gap_bounds_of_interior ht hu).1)

theorem score_eq_iff {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    M t = 65/64 ↔ t = first ∨ t = second := by
  have hq : 0 < quotient (Real.sqrt 11) (2*t-1) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/25)
      (quotient_bounds (y := 2*t-1) (by rw [abs_le]; constructor <;> linarith)).1
  rw [eq_comm, ← sub_eq_zero, gap_eq ht hu]
  simp [mul_eq_zero, hq.ne', sub_eq_zero]

end OracleCount.FixedBin
