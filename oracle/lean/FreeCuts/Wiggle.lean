module

public import FreeCuts.WiggleLaw

/-!
# The wiggling density is exactly as ambiguous as the uniform one

For `f = 1 + κ cos(2πnx)` on [0,1] with `0 ≤ κ < 1/2` the least and the greatest number of bins of
the optimal histograms of `n` observations have the same law as for the uniform density, and the
expected gap between them is of order `√n`. For `κ > 0` this `f` is constant on no interval.

`IsWiggle.mMin_mMax` in `WiggleOptimal.lean` is the deterministic theorem, for all wiggles with
period `1/n`. `IsWiggle.law_eq` and `IsWiggle.gap` in `WiggleLaw.lean` are the general forms of the
results on the law.
-/

open MeasureTheory Set Real
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {κ : ℝ}

/-- The uniform density on [0,1]. -/
def uniform (x : ℝ) : ℝ := if x ∈ Icc (0 : ℝ) 1 then 1 else 0

/-- The density `1 + κ cos(2πnx)` on [0,1], zero outside. -/
def wiggle (κ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) 1 then 1 + κ * cos (2 * π * n * x) else 0

theorem wiggle_zero (n : ℕ) : wiggle 0 n = uniform := by
  ext x; simp [wiggle, uniform]

theorem integral_wave (hn : 0 < n) (κ : ℝ) (k : ℕ) :
    ∫ x in (0 : ℝ)..(k : ℝ) / n, κ * cos (2 * π * n * x) = 0 := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have h : 2 * π * n * ((k : ℝ) / n) = (2 * k : ℕ) * π := by push_cast; field_simp
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun x => cos x)
    (by positivity), integral_cos, h, sin_nat_mul_pi]
  simp

theorem isWiggle_wiggle (hn : 0 < n) (h0 : 0 ≤ κ) (h1 : κ < 1 / 2) :
    IsWiggle (wiggle κ n) n κ := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have hc : Continuous fun x : ℝ => 1 + κ * cos (2 * π * n * x) := by fun_prop
  have hb : ∀ x : ℝ, |κ * cos (2 * π * n * x)| ≤ κ := fun x => by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_right h0 (abs_cos_le_one _)
  have he : wiggle κ n = (Icc (0 : ℝ) 1).indicator fun x => 1 + κ * cos (2 * π * n * x) := by
    ext x; simp [wiggle, indicator]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun x => κ * cos (2 * π * n * x), ?_, ?_, hb, ?_⟩
  · rw [he]; exact hc.measurable.indicator measurableSet_Icc
  · intro x
    unfold wiggle; split_ifs
    · linarith [(abs_le.1 (hb x)).1]
    · exact le_rfl
  · intro x hx; simp only [wiggle, hx, ite_false]
  · rw [he]; exact hc.integrableOn_Icc.integrable_indicator measurableSet_Icc
  · have h2 : ∫ x in (0 : ℝ)..1, wiggle κ n x = ∫ x in (0 : ℝ)..1, (1 + κ * cos (2 * π * n * x)) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx; simp only [wiggle, hx, ite_true]
    have h3 := integral_wave hn κ n
    rw [div_self n0] at h3
    rw [h2, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ => κ * cos (2 * π * n * x)).intervalIntegrable _ _), h3]
    simp
  · intro x
    have : 2 * π * n * (x + 1 / n) = 2 * π * n * x + 2 * π := by field_simp
    simp only [this, cos_add_two_pi]
  · simpa using integral_wave hn κ 1
  · intro x hx; simp only [wiggle, hx, ite_true]

theorem isWiggle_uniform (hn : 0 < n) : IsWiggle uniform n 0 := by
  rw [← wiggle_zero n]; exact isWiggle_wiggle hn le_rfl (by norm_num)

/-! ## Results -/

/-- **The numbers of bins.** Draw `n` observations from `f = 1 + κ cos(2πnx)`, `0 ≤ κ < 1/2`. Almost
surely the least number of bins of an optimal histogram is one, and the greatest is one plus the
number of `0 < i < n` for which exactly `i` observations are below `i/n`. -/
theorem wiggle_bins (hn : 0 < n) (h0 : 0 ≤ κ) (h1 : κ < 1 / 2) :
    ∀ᵐ X ∂sampleLaw (wiggle κ n) n, mMin (wiggle κ n) X = 1 ∧
      mMax (wiggle κ n) X =
        1 + ((Finset.Ioo 0 n).filter fun i : ℕ => below X ((i : ℝ) / n) = i).card :=
  (isWiggle_wiggle hn h0 h1).ae_eq hn h1

/-- **The same law as for the uniform density.** The least and the greatest number of bins of the
optimal histograms have the same joint law for `1 + κ cos(2πnx)` as for the uniform density. -/
theorem wiggle_law_eq_uniform (hn : 0 < n) (h0 : 0 ≤ κ) (h1 : κ < 1 / 2) (A : Set (ℕ × ℕ)) :
    sampleLaw (wiggle κ n) n {X | (mMin (wiggle κ n) X, mMax (wiggle κ n) X) ∈ A} =
      sampleLaw uniform n {X | (mMin uniform X, mMax uniform X) ∈ A} :=
  (isWiggle_wiggle hn h0 h1).law_eq hn h1 (by norm_num) (isWiggle_uniform hn) A

/-- **An expected gap of order `√n`.** The expected difference between the greatest and the least
number of bins of the optimal histograms is at least `c √n`, with one `c > 0` for all `n ≥ 2` and
all `0 ≤ κ < 1/2`. -/
theorem wiggle_gap : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (κ : ℝ), 2 ≤ n → 0 ≤ κ → κ < 1 / 2 →
    ENNReal.ofReal (c * √n) ≤
      ∫⁻ X, ((mMax (wiggle κ n) X : ℝ≥0∞) - (mMin (wiggle κ n) X : ℝ≥0∞))
        ∂sampleLaw (wiggle κ n) n :=
  ⟨1 / 12, by norm_num, fun _ _ hn h0 h1 => (isWiggle_wiggle (by omega) h0 h1).gap hn h1⟩

/-- For `κ ≠ 0` the density `1 + κ cos(2πnx)` is constant on no open interval in [0,1]. -/
theorem wiggle_not_const (hn : 0 < n) (hκ : κ ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ¬ ∃ c, ∀ x ∈ Ioo a b, wiggle κ n x = c := by
  rintro ⟨c, hc⟩
  have w0 : 2 * π * n ≠ 0 := by positivity
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * π * n * x) (2 * π * n) x := fun x => by
    simpa using (hasDerivAt_id x).const_mul (2 * π * n)
  have h1 : ∀ x ∈ Ioo a b, sin (2 * π * n * x) = 0 := by
    intro x hx
    have e : (fun x : ℝ => cos (2 * π * n * x)) =ᶠ[nhds x] fun _ => (c - 1) / κ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have := hc y hy
      rw [wiggle, ite_eq_left ⟨ha.trans hy.1.le, hy.2.le.trans hb⟩] at this
      rw [← this]; field_simp; ring
    have := (hd x).cos.unique ((hasDerivAt_const x ((c - 1) / κ)).congr_of_eventuallyEq e)
    simpa [w0, pi_ne_zero, hn.ne'] using this
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
  have e : (fun x : ℝ => sin (2 * π * n * x)) =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using h1 y hy
  have h2 := (hd x).sin.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e)
  have h3 : cos (2 * π * n * x) = 0 := (mul_eq_zero.1 h2).resolve_right w0
  have := sin_sq_add_cos_sq (2 * π * n * x)
  rw [h1 x hx, h3] at this; norm_num at this

end FreeCuts
