module

public import RegularSecond.Half.Windows

/-! # Few large and many small pieces

Of a set of pieces with mass at most Q and energy at most A, at most 2r have mass at least Q/r or
energy at least A/r. The others are low. For the large ones a weight that is linear in mass and
energy replaces Hölder's inequality. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {P E : ℤ → ℝ} {q e r : ℝ}

/-- Large pieces: mass at least q or energy at least e. -/
def Large (P E : ℤ → ℝ) (q e : ℝ) (i : ℤ) : Prop := q ≤ P i ∨ e ≤ E i

def weight (P E : ℤ → ℝ) (q e : ℝ) (i : ℤ) : ℝ := 1 + P i / q + E i / e

theorem height_nonneg (p e : ℝ) : 0 ≤ height p e := by unfold height; positivity

theorem height_mono {p p' e e' : ℝ} (hp : 0 ≤ p) (h : p ≤ p') (he : e ≤ e') :
    height p e ≤ height p' e' := by
  unfold height
  have := hp.trans h
  gcongr

theorem height_pos (hq : 0 < q) (he : 0 < e) : 0 < height q e := by unfold height; positivity

theorem one_le_weight (hq : 0 < q) (he : 0 < e) (hP : ∀ i, 0 ≤ P i) (hE : ∀ i, 0 ≤ E i) (i : ℤ) :
    1 ≤ weight P E q e i := by
  have := div_nonneg (hP i) hq.le
  have := div_nonneg (hE i) he.le
  unfold weight; linarith

theorem mass_le_weight (hq : 0 < q) (he : 0 < e) (hE : ∀ i, 0 ≤ E i) (i : ℤ) :
    P i ≤ q * weight P E q e i := by
  have h1 : q * (P i / q) = P i := by field_simp
  have := mul_nonneg hq.le (div_nonneg (hE i) he.le)
  unfold weight; linarith

theorem height_le_weight (hq : 0 < q) (he : 0 < e) (hP : ∀ i, 0 ≤ P i) (hE : ∀ i, 0 ≤ E i)
    (i : ℤ) : height (P i) (E i) ≤ height q e * weight P E q e i := by
  have ha := div_nonneg (hP i) hq.le
  have hb := div_nonneg (hE i) he.le
  have h1 : P i * √(E i) = (q * √e) * (P i / q * √(E i / e)) := by
    rw [sqrt_div (hE i)]; field_simp
  unfold height
  rw [h1, sqrt_mul (by positivity), mul_assoc (3 / 2)]
  gcongr
  unfold weight
  set a := P i / q
  set b := E i / e
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h2 : √b ≤ 1 + b := by
    nlinarith [sq_sqrt hb, sq_nonneg (√b - 1), sqrt_nonneg b]
  nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_nonneg ha hb]

/-- The large pieces are few and their weights sum to at most 4r. -/
theorem large_card {T : Finset ℤ} (hr : 0 < r) {Q A : ℝ} (hQ : 0 < Q) (hA : 0 < A)
    (hP : ∀ i, 0 ≤ P i) (hE : ∀ i, 0 ≤ E i) (hT : ∀ i ∈ T, Large P E (Q / r) (A / r) i)
    (h1 : ∑ i ∈ T, P i ≤ Q) (h2 : ∑ i ∈ T, E i ≤ A) :
    (T.card : ℝ) ≤ 2 * r ∧ ∑ i ∈ T, weight P E (Q / r) (A / r) i ≤ 4 * r := by
  have hs : ∑ i ∈ T, (P i / (Q / r) + E i / (A / r)) ≤ 2 * r := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have g1 : (∑ i ∈ T, P i) / (Q / r) ≤ r := by
      rw [div_le_iff₀ (by positivity)]; exact h1.trans (by field_simp; rfl)
    have g2 : (∑ i ∈ T, E i) / (A / r) ≤ r := by
      rw [div_le_iff₀ (by positivity)]; exact h2.trans (by field_simp; rfl)
    linarith
  have hc : (T.card : ℝ) ≤ 2 * r := by
    refine le_trans ?_ hs
    rw [← nsmul_one, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    have p1 : 0 ≤ P i / (Q / r) := div_nonneg (hP i) (by positivity)
    have p2 : 0 ≤ E i / (A / r) := div_nonneg (hE i) (by positivity)
    rcases hT i hi with h | h
    · have := (one_le_div (by positivity)).mpr h; linarith
    · have := (one_le_div (by positivity)).mpr h; linarith
  refine ⟨hc, ?_⟩
  simp only [weight, add_assoc]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

theorem small_height (hP : ∀ i, 0 ≤ P i) {i : ℤ} (hi : ¬ Large P E q e i) :
    height (P i) (E i) ≤ height q e := by
  unfold Large at hi
  push Not at hi
  exact height_mono (hP i) hi.1.le hi.2.le

/-- The gain bound is linear in the weight. -/
theorem gainBound_weight {s m L w : ℝ} (hw : 0 ≤ w) :
    gainBound s (m * w) (L * w) = w * gainBound s m L := by
  unfold gainBound
  rw [show s * (m * w * (L * w)) = w ^ 2 * (s * (m * L)) by ring, sqrt_mul (sq_nonneg w),
    sqrt_sq hw]
  ring

/-- In units of the loss. -/
theorem gainBound_div {n h s φ Q : ℝ} (hn : 0 < n) (hh : 0 < h) :
    gainBound s (2 * (n * h * φ)) (n * Q) / (n ^ 2 * h) =
      4 * √(2 * (s * (φ * Q))) / (n * √h) + 8 * (s * φ) / n := by
  unfold gainBound
  have h1 := sq_sqrt hh.le
  have h2 : 0 < √h := sqrt_pos.mpr hh
  rw [show s * (2 * (n * h * φ) * (n * Q)) = (n ^ 2 * h) * (2 * (s * (φ * Q))) by ring,
    sqrt_mul (by positivity), sqrt_mul (sq_nonneg n), sqrt_sq hn.le]
  set y := √(2 * (s * (φ * Q)))
  have h3 : h = √h ^ 2 := h1.symm
  rw [add_div]
  congr 1
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    calc _ = 4 * n ^ 2 * y * (√h) ^ 2 := by ring
      _ = _ := by rw [h1]; ring
  · field_simp; ring

end OracleCount.RegularSecond
