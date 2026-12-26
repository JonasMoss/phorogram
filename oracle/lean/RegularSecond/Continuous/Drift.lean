module
public import RegularSecond.Continuous.BilWave

/-! # Expansion of the drift for real grids -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
open Spline (wav saw)
variable {U : Set ℝ} {f v e w g d : ℝ → ℝ} {C c δ h a T : ℝ} {n : ℕ}

/-- Error terms in the population drift, apart from the oscillatory integral. -/
def rest (A C δ h D : ℝ) : ℝ :=
  (√(2 * C * δ) + h / δ * √A) * D + 2 * (√(2 * C * h) * (2 * (D + √(2 * C * δ))))

/-- Expansion at arbitrary width and origin, centered at the leading slope term. -/
theorem cross_exp (D : LineSpline.Dens U f v C) (E : Err U δ f v g d) (hδ : 0 < δ)
    (h1 : δ ≤ 1) (hh : 0 < h) (hle : h ≤ 1) (ha : Aligned U a) :
    |crossAt a f h (fun x => g x - f x) - sig v d δ * h ^ 2 / 12| ≤
    h ^ 2 * (rest (∫ x, v x ^ 2) C δ h (nrm d) + |wave v δ (1 / h) (a / h)|) := by
  have hv := D.mod.sq
  have hr := dev_memLp hδ hv
  have hw := E.h1.slope
  obtain ⟨G, hG⟩ := E.step
  have h2 := bil D.h1 E.h1 D.dom hh ha
  have h3 := wave_step (G := G) D.mod D.dom hδ h1 hh a (hG ▸ E.sq)
  have eG : (fun x => G (bin δ 0 x)) = d := hG.symm
  have h3 : |∫ x, v x * d x * wav (1 / h * x - a / h)| ≤ (√(2 * C * δ) + h / δ * √(∫ x, v x ^ 2)) * nrm d := by
    rw [nrm, ← eG]; exact h3
  have i1 := int3 hv E.sq (1 / h) (a / h)
  have i2 := int3 hv hr (1 / h) (a / h)
  have i3 : Integrable (fun x => v x * (d x - dev v δ x) / 12) := (hv.integrable_mul hw).div_const 12
  have i4 : Integrable (fun x => v x * d x * wav (1 / h * x - a / h) - v x * dev v δ x * wav (1 / h * x - a / h)) := i1.sub i2
  have e : ∫ x, v x * (d x - dev v δ x) * saw (1 / h * x - a / h) =
      (∫ x, v x * d x * wav (1 / h * x - a / h)) - wave v δ (1 / h) (a / h) + sig v d δ / 12 := by
    rw [wave, sig, ← integral_div, ← integral_sub i1 i2, ← integral_add i4 i3]
    congr 1; ext x; simp only [wav]; ring
  rw [e] at h2
  have h5 : 2 * h ^ 2 * (√(∫ x, Shift.dev a v h x ^ 2) * √(∫ x, (d x - dev v δ x) ^ 2)) ≤
      2 * h ^ 2 * (√(2 * C * (h)) * (2 * (nrm d + √(2 * C * δ)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (shift_dev_norm D.mod D.dom ha hh hle) (slope_norm D E hδ h1)
      (sqrt_nonneg _) (sqrt_nonneg _)) (by positivity)
  have h6 := h2.trans h5
  set z := ∫ x, v x * d x * wav (1 / h * x - a / h)
  set X := crossAt a f h (fun x => g x - f x) with hX
  change |X - h ^ 2 * (z - wave v δ (1 / h) (a / h) + sig v d δ / 12)| ≤ _ at h6
  have e2 : X - sig v d δ * h ^ 2 / 12 =
      (X - h ^ 2 * (z - wave v δ (1 / h) (a / h) + sig v d δ / 12)) + h ^ 2 * (z - wave v δ (1 / h) (a / h)) := by
    ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  have h7 : |h ^ 2 * (z - wave v δ (1 / h) (a / h))| ≤
      h ^ 2 * ((√(2 * C * δ) + h / δ * √(∫ x, v x ^ 2)) * nrm d + |wave v δ (1 / h) (a / h)|) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 2)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by gcongr)) (by positivity)
  refine (add_le_add h6 h7).trans_eq ?_
  rw [rest]; ring

/-- The error after removing the common term. The scalar r allows
the random remainder to be bounded separately. -/
def exc (f v d : ℝ → ℝ) (c : ℝ) (e : ℝ → ℝ) (n : ℕ) (h a r : ℝ) : ℝ :=
  2 * crossAt a f h e + 2 * r - sig v d (gap4 c n) / (6 * lineCount v n ^ 2)

theorem exc_le (D : LineSpline.Dens U f v C) (E : Err U (gap4 c n) f v g d)
    (hδ : 0 < gap4 c n) (hδ1 : gap4 c n ≤ 1) (hh : 0 < h) (hle : h ≤ 1) (ha : Aligned U a)
    (hM : 0 < lineCount v n) (r : ℝ) :
    |exc f v d c (fun x => g x - f x) n h a r| ≤
      2 * (rest (∫ x, v x ^ 2) C (gap4 c n) h (nrm d) * h ^ 2) +
      2 * (|wave v (gap4 c n) (1 / h) (a / h)| * h ^ 2) +
      √(∫ x, v x ^ 2) * (2 * (nrm d + √(2 * C * gap4 c n))) *
        (|1 / h - lineCount v n| * (h * (lineCount v n)⁻¹ ^ 2 + h ^ 2 * (lineCount v n)⁻¹)) +
      2 * |r| := by
  have h1 := cross_exp D E hδ hδ1 hh hle ha
  have h2 := sig_le D E hδ hδ1
  set M := lineCount v n
  set z := crossAt a f h fun x => g x - f x
  set s := sig v d (gap4 c n)
  have e : exc f v d c (fun x => g x - f x) n h a r = 2 * (z - s * h ^ 2 / 12) +
      s / 6 * ((M - 1 / h) * (h * M⁻¹ ^ 2 + h ^ 2 * M⁻¹)) + 2 * r := by
    change 2 * z + 2 * r - s / (6 * M ^ 2) = _
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq ?_
    ring
  · have hq : 0 ≤ h * M⁻¹ ^ 2 + h ^ 2 * M⁻¹ := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_sub_comm M]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have := abs_nonneg s
    linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

end OracleCount.RegularSecond.Continuous
