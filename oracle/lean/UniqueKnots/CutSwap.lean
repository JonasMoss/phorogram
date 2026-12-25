module

public import Rigid.Interface

/-!
# The loss of one bin as a function of its two ends

Take high bins that contain the same number of observations: `f` varies by at most `ω` on the bin,
and the height is more than `4ω`. Then the loss is strictly submodular in the two ends of the bin
(`swap_lt`), and the force of the bin at a fixed end is strictly monotone in the other end
(`edge_left`, `edge_right`). Everything is algebra. No derivative of `f` is used.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace UniqueKnots
open FreeCuts Rigid

variable {n : ℕ} {f : ℝ → ℝ} {ω : ℝ} {p q : Knot}

/-- `f` varies by at most `ω` on the bin, and the bin is higher than `4ω`. -/
structure High (f : ℝ → ℝ) (n : ℕ) (ω : ℝ) (p q : Knot) : Prop where
  osc : ∀ x ∈ Icc p.1 q.1, ∀ y ∈ Icc p.1 q.1, |f x - f y| ≤ ω
  high : 4 * ω < height n p q

theorem High.nonneg (h : High f n ω p q) (hpq : p.1 < q.1) : 0 ≤ ω := by
  simpa using h.osc p.1 (left_mem_Icc.2 hpq.le) p.1 (left_mem_Icc.2 hpq.le)

/-- The share of a high bin is more than `4ω` times its length. -/
theorem High.share (h : High f n ω p q) (hpq : p.1 < q.1) :
    0 < (n : ℝ) ∧ 4 * ω * (q.1 - p.1) < ((q.2 : ℝ) - p.2) / n := by
  have h0 := h.nonneg hpq
  have h1 := h.high
  have h2 := sub_pos.2 hpq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [height] at h1; linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨n0, ?_⟩
  rwa [height, ← div_div, lt_div_iff₀ h2] at h1

/-- The integral over a part of the bin is close to its length times `w`. -/
theorem near_integral (hf : Integrable f) {a b w : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, |f x - w| ≤ ω) : |(∫ x in a..b, f x) - (b - a) * w| ≤ (b - a) * ω := by
  have h1 : (∫ x in a..b, f x) - (b - a) * w = ∫ x in a..b, (f x - w) := by
    rw [intervalIntegral.integral_sub hf.intervalIntegrable intervalIntegrable_const]; simp
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ω)
    (f := fun x => f x - w) fun x hx => h x (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hx))
  rw [h1, mul_comm _ ω]
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] using h2

/-- The algebra of `swap_lt`: the difference has a factor in which both terms are positive. -/
theorem swap_algebra {c a m d A B D : ℝ} (hc : 0 < c) (ha : 0 < a) (hm : 0 < m) (hd : 0 < d)
    (h1 : 0 < a * c + 2 * (m * A - a * B)) (h2 : 0 < d * c + 2 * (m * D - d * B)) :
    (c / (a + m)) ^ 2 * (a + m) - 2 * (c / (a + m)) * (A + B) +
      ((c / (m + d)) ^ 2 * (m + d) - 2 * (c / (m + d)) * (B + D)) <
    (c / (a + m + d)) ^ 2 * (a + m + d) - 2 * (c / (a + m + d)) * (A + B + D) +
      ((c / m) ^ 2 * m - 2 * (c / m) * B) := by
  have e : (c / (a + m + d)) ^ 2 * (a + m + d) - 2 * (c / (a + m + d)) * (A + B + D) +
      ((c / m) ^ 2 * m - 2 * (c / m) * B) -
      ((c / (a + m)) ^ 2 * (a + m) - 2 * (c / (a + m)) * (A + B) +
      ((c / (m + d)) ^ 2 * (m + d) - 2 * (c / (m + d)) * (B + D))) =
      c / ((a + m + d) * m) * (d * (a * c + 2 * (m * A - a * B)) / (a + m) +
        a * (d * c + 2 * (m * D - d * B)) / (m + d)) := by
    field_simp; ring
  have : 0 < c / ((a + m + d) * m) * (d * (a * c + 2 * (m * A - a * B)) / (a + m) +
        a * (d * c + 2 * (m * D - d * B)) / (m + d)) := by positivity
  linarith

/-- **Strict submodularity.** If one bin lies strictly inside of the other, both with the same
counts, the loss gets smaller if they exchange their right ends. -/
theorem swap_lt (hf : Integrable f) {l l' r' r : ℝ} {i j : ℕ} (h1 : l < l') (h2 : l' < r')
    (h3 : r' < r) (h : High f n ω (l, i) (r, j)) :
    binLoss f n (l, i) (r', j) + binLoss f n (l', i) (r, j) <
      binLoss f n (l, i) (r, j) + binLoss f n (l', i) (r', j) := by
  obtain ⟨n0, hs⟩ := h.share (h1.trans (h2.trans h3))
  have w0 := h.nonneg (h1.trans (h2.trans h3))
  have ho := h.osc
  simp only at hs ho w0
  have near {a b : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ r) :=
    abs_le.1 (near_integral hf hab fun x hx => ho x ⟨ha.trans hx.1, hx.2.trans hb⟩ l
      ⟨le_rfl, (h1.trans (h2.trans h3)).le⟩)
  have hA := near le_rfl h1.le (h2.trans h3).le
  have hB := near h1.le h2.le h3.le
  have hD := near (h1.trans h2).le h3.le le_rfl
  have ii (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable
  have a0 := sub_pos.2 h1
  have m0 := sub_pos.2 h2
  have d0 := sub_pos.2 h3
  unfold binLoss height
  simp only [← div_div]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii l l') (ii l' r),
    ← intervalIntegral.integral_add_adjacent_intervals (ii l l') (ii l' r'),
    ← intervalIntegral.integral_add_adjacent_intervals (ii l' r') (ii r' r)]
  generalize ((j : ℝ) - i) / n = c at *
  generalize (∫ x in l..l', f x) = A at *
  generalize (∫ x in l'..r', f x) = B at *
  generalize (∫ x in r'..r, f x) = D at *
  generalize f l = w at *
  have e1 : r - l = (l' - l) + (r' - l') + (r - r') := by ring
  have e2 : r' - l = (l' - l) + (r' - l') := by ring
  have e3 : r - l' = (r' - l') + (r - r') := by ring
  rw [e1] at hs
  rw [e1, e2, e3]
  generalize l' - l = a at *
  generalize r' - l' = m at *
  generalize r - r' = d at *
  have hc : 4 * ω * m ≤ 4 * ω * (a + m + d) := by gcongr; linarith
  have key {a A : ℝ} (a0 : 0 < a) (hA : -(a * ω) ≤ A - a * w) :
      0 < a * c + 2 * (m * A - a * B) := by
    have k1 := mul_lt_mul_of_pos_left (hc.trans_lt hs) a0
    have k2 := mul_le_mul_of_nonneg_left hA m0.le
    have k3 := mul_le_mul_of_nonneg_left hB.2 a0.le
    linarith
  have := swap_algebra (B := B) (lt_of_le_of_lt (by positivity) hs) a0 m0 d0 (key a0 hA.1)
    (key d0 hD.1)
  linarith

/-- The algebra of `edge_left` and `edge_right`. Here `I` is the integral of `f - f(y)`. -/
theorem edge_algebra {c h k I J : ℝ} (hk : 0 < k) (hkh : k < h) (h0 : 0 ≤ ω)
    (hc : 4 * ω * h < c) (hI : |I - J| ≤ (h - k) * ω) (hJ : |J| ≤ k * ω) :
    (c / h) ^ 2 - 2 * (c / h) * (I / h) < (c / k) ^ 2 - 2 * (c / k) * (J / k) := by
  have h1 : 0 < h := hk.trans hkh
  have c0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  have e : (c / k) ^ 2 - 2 * (c / k) * (J / k) - ((c / h) ^ 2 - 2 * (c / h) * (I / h)) =
      c / (h ^ 2 * k ^ 2) * ((h - k) * (h + k) * (c - 2 * J) + 2 * k ^ 2 * (I - J)) := by
    field_simp; ring
  have h2 := (abs_le.1 hI).1
  have h3 := (abs_le.1 hJ).2
  have a1 : k * ω ≤ h * ω := by gcongr
  have a2 : 2 * h * ω < c - 2 * J := by linarith
  have a3 := mul_lt_mul_of_pos_left a2 (mul_pos (sub_pos.2 hkh) (add_pos h1 hk))
  have a4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * k ^ 2 by positivity)
  have a5 : 2 * k ^ 2 * ((h - k) * ω) ≤ (h - k) * (h + k) * (2 * h * ω) := by
    have : 0 ≤ (h - k) * ω := mul_nonneg (sub_pos.2 hkh).le h0
    have b : k ^ 2 ≤ (h + k) * h := by nlinarith
    calc 2 * k ^ 2 * ((h - k) * ω) ≤ 2 * ((h + k) * h) * ((h - k) * ω) := by gcongr
      _ = _ := by ring
  have : 0 < c / (h ^ 2 * k ^ 2) * ((h - k) * (h + k) * (c - 2 * J) + 2 * k ^ 2 * (I - J)) :=
    mul_pos (by positivity) (by linarith)
  linarith

theorem edge_eq (hf : Integrable f) (hpq : p.1 < q.1) (y : ℝ) : edge f n p q y =
    (((q.2 : ℝ) - p.2) / n / (q.1 - p.1)) ^ 2 - 2 * (((q.2 : ℝ) - p.2) / n / (q.1 - p.1)) *
      ((∫ x in p.1..q.1, (f x - f y)) / (q.1 - p.1)) := by
  have := (sub_pos.2 hpq).ne'
  rw [intervalIntegral.integral_sub hf.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_div (∫ x in p.1..q.1, f x),
    mul_div_cancel_left₀ _ this]
  simp only [edge, height, mean, div_div]
  ring

/-- The force of a bin at its right end grows if the left end moves to the right. -/
theorem edge_left (hf : Integrable f) {l l' y : ℝ} {i j : ℕ} (h1 : l < l') (h2 : l' < y)
    (h : High f n ω (l, i) (y, j)) :
    edge f n (l, i) (y, j) y < edge f n (l', i) (y, j) y := by
  have hly := h1.trans h2
  have ii (a b : ℝ) : IntervalIntegrable (fun x => f x - f y) volume a b :=
    hf.intervalIntegrable.sub intervalIntegrable_const
  have near {a b : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ y) :
      |∫ x in a..b, (f x - f y)| ≤ (b - a) * ω := by
    have := near_integral hf hab fun x hx => h.osc x ⟨ha.trans hx.1, hx.2.trans hb⟩ y
      ⟨hly.le, le_rfl⟩
    rwa [intervalIntegral.integral_sub hf.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [edge_eq hf hly, edge_eq hf h2]
  refine edge_algebra (sub_pos.2 h2) (by simpa using h1) (h.nonneg hly) (h.share hly).2 ?_
    (near h1.le h2.le le_rfl)
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii l l') (ii l' y), add_sub_cancel_right]
  exact (near le_rfl h1.le h2.le).trans_eq (by ring)

/-- The force of a bin at its left end falls if the right end moves to the right. -/
theorem edge_right (hf : Integrable f) {y r' r : ℝ} {i j : ℕ} (h1 : y < r') (h2 : r' < r)
    (h : High f n ω (y, i) (r, j)) :
    edge f n (y, i) (r, j) y < edge f n (y, i) (r', j) y := by
  have hly := h1.trans h2
  have ii (a b : ℝ) : IntervalIntegrable (fun x => f x - f y) volume a b :=
    hf.intervalIntegrable.sub intervalIntegrable_const
  have near {a b : ℝ} (ha : y ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
      |∫ x in a..b, (f x - f y)| ≤ (b - a) * ω := by
    have := near_integral hf hab fun x hx => h.osc x ⟨ha.trans hx.1, hx.2.trans hb⟩ y
      ⟨le_rfl, hly.le⟩
    rwa [intervalIntegral.integral_sub hf.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [edge_eq hf hly, edge_eq hf h1]
  refine edge_algebra (sub_pos.2 h1) (by simpa using h2) (h.nonneg hly) (h.share hly).2 ?_
    (near le_rfl h1.le h2.le)
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii y r') (ii r' r), add_sub_cancel_left]
  exact (near h1.le h2.le le_rfl).trans_eq (by ring)

end UniqueKnots
