module

public import FreeCuts.TiltAux

/-!
# Two observations: the possible histograms

A histogram of two observations has one occupied bin or two. We bound the loss in both cases, for a
density with mass 1/2 on each half of [0,1].
-/

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s u v : List Knot} {κ : ℝ}

/-! ## Occupied bins -/

theorem binLoss_of_same_count (h : p.2 = q.2) : binLoss f n p q = 0 := by simp [binLoss, height, h]

theorem loss_from_two (s : List Knot) (p : Knot) (hs : Ordered (p :: s)) (h0 : p.2 = 2)
    (h1 : ((p :: s).getLast (by simp)).2 = 2) : loss f 2 (p :: s) = 0 := by
  induction s generalizing p with
  | nil => simp [loss]
  | cons q s ih =>
    have hb := (chain_bounds _ _ hs q (by simp)).2
    rw [Ordered, List.isChain_cons_cons] at hs
    have hq : q.2 = 2 := by omega
    rw [List.getLast_cons (by simp : q :: s ≠ [])] at h1
    rw [loss, binLoss_of_same_count (h0.trans hq.symm), ih q hs.2 hq h1, zero_add]

theorem loss_from_one (s : List Knot) (p : Knot) (hs : Ordered (p :: s)) (h0 : p.2 = 1)
    (h1 : ((p :: s).getLast (by simp)).2 = 2) :
    ∃ a ∈ p :: s, ∃ b ∈ p :: s, a.2 = 1 ∧ b.2 = 2 ∧ p.1 ≤ a.1 ∧ a.1 < b.1 ∧
      loss f 2 (p :: s) = binLoss f 2 a b := by
  induction s generalizing p with
  | nil => simp at h1; omega
  | cons q s ih =>
    have hb := (chain_bounds _ _ hs q (by simp)).2
    rw [Ordered, List.isChain_cons_cons] at hs
    rw [List.getLast_cons (by simp : q :: s ≠ [])] at h1 hb
    rw [loss]
    rcases (by omega : q.2 = 1 ∨ q.2 = 2) with hq | hq
    · obtain ⟨a, ha, b, hb, h2, h3, h4, h5, h6⟩ := ih q hs.2 hq h1
      exact ⟨a, by simp [List.mem_cons.1 ha], b, by simp [List.mem_cons.1 hb], h2, h3,
        hs.1.1.le.trans h4, h5, by rw [binLoss_of_same_count (h0.trans hq.symm), h6, zero_add]⟩
    · exact ⟨p, by simp, q, by simp, h0, hq, le_rfl, hs.1.1, by
        rw [loss_from_two s q hs.2 hq h1, add_zero]⟩

theorem loss_from_zero (s : List Knot) (p : Knot) (hs : Ordered (p :: s)) (h0 : p.2 = 0)
    (h1 : ((p :: s).getLast (by simp)).2 = 2) :
    (∃ a ∈ p :: s, ∃ b ∈ p :: s, a.2 = 0 ∧ b.2 = 2 ∧ a.1 < b.1 ∧
      loss f 2 (p :: s) = binLoss f 2 a b) ∨
    ∃ a ∈ p :: s, ∃ b ∈ p :: s, ∃ c ∈ p :: s, ∃ d ∈ p :: s,
      a.2 = 0 ∧ b.2 = 1 ∧ c.2 = 1 ∧ d.2 = 2 ∧ a.1 < b.1 ∧ b.1 ≤ c.1 ∧ c.1 < d.1 ∧
      loss f 2 (p :: s) = binLoss f 2 a b + binLoss f 2 c d := by
  induction s generalizing p with
  | nil => simp at h1; omega
  | cons q s ih =>
    have hb := (chain_bounds _ _ hs q (by simp)).2
    rw [Ordered, List.isChain_cons_cons] at hs
    rw [List.getLast_cons (by simp : q :: s ≠ [])] at h1 hb
    rw [loss]
    rcases (by omega : q.2 = 0 ∨ q.2 = 1 ∨ q.2 = 2) with hq | hq | hq
    · rw [binLoss_of_same_count (h0.trans hq.symm), zero_add]
      rcases ih q hs.2 hq h1 with ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, c, hc, d, hd, h⟩
      · exact Or.inl ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, h⟩
      · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb,
          c, List.mem_cons_of_mem _ hc, d, List.mem_cons_of_mem _ hd, h⟩
    · obtain ⟨c, hc, d, hd, h2, h3, h4, h5, h6⟩ := loss_from_one (f := f) s q hs.2 hq h1
      exact Or.inr ⟨p, by simp, q, by simp, c, List.mem_cons_of_mem _ hc, d,
        List.mem_cons_of_mem _ hd, h0, hq, h2, h3, hs.1.1, h4, h5, by rw [h6]⟩
    · exact Or.inl ⟨p, by simp, q, by simp, h0, hq, hs.1.1, by
        rw [loss_from_two s q hs.2 hq h1, add_zero]⟩

theorem binLoss_one (h : p.1 < q.1) (hc : q.2 = p.2 + 1) :
    binLoss f 2 p q = (1 / 4 - ∫ x in p.1..q.1, f x) / (q.1 - p.1) := by
  have : 0 < q.1 - p.1 := sub_pos.2 h
  simp only [binLoss, height, hc]; push_cast; field_simp; ring

theorem binLoss_both (h : p.1 < q.1) (hc : q.2 = p.2 + 2) :
    binLoss f 2 p q = (1 - 2 * ∫ x in p.1..q.1, f x) / (q.1 - p.1) := by
  have : 0 < q.1 - p.1 := sub_pos.2 h
  simp only [binLoss, height, hc]; push_cast; field_simp; ring

/-! ## The inequality for a first bin that reaches over the centre

The first bin is `[1/2 - a, 1/2 + g]` with mass `m' + m`. The second one has length `h` and
mass `P`. -/

theorem cross_poly {a g m m' : ℝ} (k0 : 0 ≤ κ) (k1 : 16 * κ ^ 2 ≤ 3) (a0 : 0 ≤ a)
    (a1 : a ≤ 1 / 2) (g0 : 0 ≤ g) (g1 : g ≤ 1 / 2) (m0 : (1 - κ) * g ≤ m) (m1 : m ≤ (1 + κ) * g)
    (n1 : m' ≤ (1 + κ) * a) (n2 : m' ≤ κ / 2 + (1 - κ) * a) :
    0 ≤ (1 / 4 - (m' + m)) * (1 / 2 - g) + (m - 1 / 4) * (g + a) + (g + a) * (1 / 2 - g) := by
  have k2 : κ ≤ 1 / 2 := by nlinarith
  have K0 : 0 ≤ 1 / 2 - g := by linarith
  -- the case `a = 1/4`
  have q1 : 0 ≤ (-κ / 4 - m) * (1 / 2 - g) + (m - 1 / 4) * (g + 1 / 4) +
      (g + 1 / 4) * (1 / 2 - g) := by
    rcases le_total g (1 / 8) with h | h
    · have e1 : 0 ≤ ((1 + κ) * g - m) * (1 / 4 - 2 * g) :=
        mul_nonneg (by linarith) (by linarith)
      have e2 : 0 ≤ (1 + 2 * κ) * g ^ 2 - g / 4 + (1 - 2 * κ) / 16 := by
        have : 0 ≤ 4 * (1 + 2 * κ) * ((1 + 2 * κ) * g ^ 2 - g / 4 + (1 - 2 * κ) / 16) := by
          nlinarith [sq_nonneg (2 * (1 + 2 * κ) * g - 1 / 4)]
        exact nonneg_of_mul_nonneg_right this (by linarith)
      nlinarith
    · have e1 : 0 ≤ (m - (1 - κ) * g) * (2 * g - 1 / 4) :=
        mul_nonneg (by linarith) (by linarith)
      have e2 : 0 ≤ (1 - 2 * κ) * (g ^ 2 - g / 4 + 1 / 16) :=
        mul_nonneg (by linarith) (by nlinarith [sq_nonneg (g - 1 / 8)])
      nlinarith
  rcases le_total a (1 / 4) with h | h
  · -- the case `a = 0`
    have q0 : 0 ≤ (1 / 4 - m) * (1 / 2 - g) + (m - 1 / 4) * g + g * (1 / 2 - g) := by
      rcases le_total g (1 / 4) with h' | h'
      · have e1 : 0 ≤ ((1 + κ) * g - m) * (1 / 2 - 2 * g) :=
          mul_nonneg (by linarith) (by linarith)
        have e2 : 0 ≤ (1 / 4 - (1 + κ) * g) * (1 / 2 - 2 * g) + g * (1 / 2 - g) := by
          nlinarith [mul_nonneg k0 (sq_nonneg (g - 1 / 8)), sq_nonneg (g - 1 / 4),
            mul_nonneg g0 (by linarith : 0 ≤ 1 / 4 - g),
            mul_nonneg (mul_nonneg k0 g0) (by linarith : 0 ≤ 1 / 4 - g)]
        nlinarith
      · have e1 : 0 ≤ (m - (1 - κ) * g) * (2 * g - 1 / 2) :=
          mul_nonneg (by linarith) (by linarith)
        have e2 : 0 ≤ ((1 - κ) * g - 1 / 4) * (2 * g - 1 / 2) + g * (1 / 2 - g) := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - κ) (by linarith : 0 ≤ g - 1 / 4),
            mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 / 2 - κ) (by linarith : 0 ≤ g - 1 / 4)) g0]
        nlinarith
    have e : 0 ≤ ((1 + κ) * a - m') * (1 / 2 - g) := mul_nonneg (by linarith) K0
    nlinarith [mul_nonneg a0 q1, mul_nonneg (by linarith : 0 ≤ 1 / 4 - a) q0]
  · -- the case `a = 1/2`
    have q2 : 0 ≤ (-(1 / 4) - m) * (1 / 2 - g) + (m - 1 / 4) * (g + 1 / 2) +
        (g + 1 / 2) * (1 / 2 - g) := by
      nlinarith [mul_nonneg g0 (by linarith : 0 ≤ m - (1 - κ) * g),
        mul_nonneg (sq_nonneg g) (by linarith : 0 ≤ 1 / 2 - κ)]
    have e : 0 ≤ (κ / 2 + (1 - κ) * a - m') * (1 / 2 - g) := mul_nonneg (by linarith) K0
    nlinarith [mul_nonneg (by linarith : 0 ≤ a - 1 / 4) q2,
      mul_nonneg (by linarith : 0 ≤ 1 / 2 - a) q1]

theorem cross_ineq {a g m m' h P : ℝ} (k0 : 0 ≤ κ) (k1 : 16 * κ ^ 2 ≤ 3) (a0 : 0 ≤ a)
    (a1 : a ≤ 1 / 2) (g0 : 0 ≤ g) (hk : 0 < g + a) (h0 : 0 < h) (h1 : h ≤ 1 / 2 - g)
    (m0 : (1 - κ) * g ≤ m) (m1 : m ≤ (1 + κ) * g)
    (n1 : m' ≤ (1 + κ) * a) (n2 : m' ≤ κ / 2 + (1 - κ) * a)
    (hP : P ≤ 1 / 2 - m - (1 - κ) * (1 / 2 - g - h)) :
    -1 ≤ (1 / 4 - (m' + m)) / (g + a) + (1 / 4 - P) / h := by
  have k2 : κ ≤ 1 / 2 := by nlinarith
  have K0 : 0 < 1 / 2 - g := by linarith
  have T := cross_poly k0 k1 a0 a1 g0 (by linarith) m0 m1 n1 n2
  have e1 : (m - 1 / 4) / (1 / 2 - g) ≤ (1 / 4 - P) / h := by
    rw [div_le_div_iff₀ K0 h0]
    have : 0 ≤ (1 / 2 - g - h) * ((1 - κ) * (1 / 2 - g) - (1 / 4 - m)) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right hP K0.le]
  have e2 : 0 ≤ (1 / 4 - (m' + m)) / (g + a) + (m - 1 / 4) / (1 / 2 - g) + 1 := by
    have : (1 / 4 - (m' + m)) / (g + a) + (m - 1 / 4) / (1 / 2 - g) + 1 =
        ((1 / 4 - (m' + m)) * (1 / 2 - g) + (m - 1 / 4) * (g + a) + (g + a) * (1 / 2 - g)) /
          ((g + a) * (1 / 2 - g)) := by
      rw [div_add_div _ _ hk.ne' K0.ne', div_add_one (by positivity)]; ring
    rw [this]; positivity
  linarith

/-! ## Probabilities of boxes -/

theorem law_Ioo (hf : IsDensity f) {a b : ℝ} (hab : a ≤ b) :
    (volume.withDensity fun x => ENNReal.ofReal (f x)) (Ioo a b) =
      ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [withDensity_apply _ measurableSet_Ioo, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (Filter.Eventually.of_forall hf.nonneg)]

theorem law_box (hf : IsDensity f) (A : Fin n → Set ℝ) :
    sampleLaw f n {X | ∀ i, X i ∈ A i} =
      ∏ i, (volume.withDensity fun x => ENNReal.ofReal (f x)) (A i) := by
  have : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hf.integrable.2
  rw [sampleLaw, ← Measure.pi_pi]; congr 1; ext X; simp

/-- A symmetric density has mass 1/2 on each half. -/
theorem half_mass (hf : IsDensity f) (hs : ∀ x, f (1 - x) = f x) :
    ∫ x in (0 : ℝ)..1 / 2, f x = 1 / 2 := by
  have h1 : ∫ x in (0 : ℝ)..1 / 2, f x = ∫ x in (1 / 2 : ℝ)..1, f x := by
    have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1 / 2) f 1
    simp only [hs] at this
    rw [this]; norm_num
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := f)
    (a := (0 : ℝ)) (b := 1 / 2) (c := 1) hf.integrable.intervalIntegrable
    hf.integrable.intervalIntegrable
  rw [hf.total] at h2; linarith

end FreeCuts
