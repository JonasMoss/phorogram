module

public import SquareRisk.Pilot.Basis

/-! # Adding steps, level by level

`det C d a w` is the sum of the steps with the coefficients C on the dyadic parts of (a,a+w], over
d levels. `det_error`: its squared distance to f minus the best line is the sum over all parts of
the squared errors of the steps, plus the squared errors of the best lines on the last level. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
variable {f : ℝ → ℝ} {a w : ℝ} {C : ℝ → ℝ → ℝ × ℝ}

/-- The coefficients of the step of f. -/
def b1 (f : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ x in a..(a+w), f x * h1 a w x
def b2 (f : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ x in a..(a+w), f x * h2 a w x

theorem Nice.left (h : Nice f) (ha : 0 ≤ a) (hw : 0 < w) (h1 : a + w ≤ 1) :
    IntervalIntegrable f volume a (a + w/2) := (h _ _ ha (by linarith) (by linarith)).1

theorem Nice.right (h : Nice f) (ha : 0 ≤ a) (hw : 0 < w) (h1 : a + w ≤ 1) :
    IntervalIntegrable f volume (a + w/2) (a + w/2 + w/2) :=
  (h _ _ (by linarith) (by linarith) (by linarith)).1

/-- An integral against a function that is linear on each half. -/
theorem split_half (h : Nice f) (ha : 0 ≤ a) (hw : 0 < w) (hb : a + w ≤ 1) {u : ℝ → ℝ}
    {A B A' B' : ℝ} (h1 : ∀ x ∈ Ioc a (a + w/2), u x = A + B * (x - (a + w/2/2)))
    (h2 : ∀ x ∈ Ioc (a + w/2) (a + w/2 + w/2), u x = A' + B' * (x - (a + w/2 + w/2/2))) :
    ∫ x in a..(a+w), f x * u x = A * mo0 f a (w/2) + B * mo1 f a (w/2) +
      (A' * mo0 f (a + w/2) (w/2) + B' * mo1 f (a + w/2) (w/2)) := by
  have i1 := h.left ha hw hb
  have i2 := h.right ha hw hb
  have j : ∀ {b c : ℝ} (d : ℝ), IntervalIntegrable f volume b c →
      IntervalIntegrable (fun x => f x * (x - d)) volume b c := fun d h =>
    h.mul_continuousOn (by fun_prop)
  have k1 : EqOn (fun x => A * f x + B * (f x * (x - (a + w/2/2)))) (fun x => f x * u x)
      (uIoc a (a + w/2)) := fun x hx => by
    rw [uIoc_of_le (by linarith)] at hx
    simp only [h1 x hx]; ring
  have k2 : EqOn (fun x => A' * f x + B' * (f x * (x - (a + w/2 + w/2/2)))) (fun x => f x * u x)
      (uIoc (a + w/2) (a + w/2 + w/2)) := fun x hx => by
    rw [uIoc_of_le (by linarith)] at hx
    simp only [h2 x hx]; ring
  have n1 := ((i1.const_mul A).add ((j _ i1).const_mul B)).congr k1
  have n2 := ((i2.const_mul A').add ((j _ i2).const_mul B')).congr k2
  rw [show a + w = a + w/2 + w/2 by ring, ← intervalIntegral.integral_add_adjacent_intervals n1 n2,
    ← intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => k1 hx),
    ← intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => k2 hx),
    intervalIntegral.integral_add (i1.const_mul A) ((j _ i1).const_mul B),
    intervalIntegral.integral_add (i2.const_mul A') ((j _ i2).const_mul B')]
  simp only [intervalIntegral.integral_const_mul]
  rfl

theorem moments (h : Nice f) (ha : 0 ≤ a) (hw : 0 < w) (hb : a + w ≤ 1) :
    mo0 f a w = mo0 f a (w/2) + mo0 f (a + w/2) (w/2) ∧
    mo1 f a w = mo1 f a (w/2) + mo1 f (a + w/2) (w/2) +
      w/4 * (mo0 f (a + w/2) (w/2) - mo0 f a (w/2)) ∧
    b1 f a w = √3 * (4 / w) * (mo1 f (a + w/2) (w/2) - mo1 f a (w/2)) ∧
    b2 f a w = 6 / w * (mo1 f a (w/2) + mo1 f (a + w/2) (w/2)) +
      (mo0 f a (w/2) - mo0 f (a + w/2) (w/2)) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := split_half h ha hw hb (u := fun _ => 1) (A := 1) (B := 0) (A' := 1) (B' := 0)
      (fun _ _ => by ring) (fun _ _ => by ring)
    simp only [mul_one] at this
    rw [mo0, this]; ring
  · rw [mo1, split_half h ha hw hb (A := -(w/4)) (B := 1) (A' := w/4) (B' := 1)
      (fun _ _ => by ring) (fun _ _ => by ring)]
    ring
  · rw [b1, split_half h ha hw hb (A := 0) (B := -(√3 * (4 / w))) (A' := 0) (B' := √3 * (4 / w))
      (fun x hx => by rw [h1, ite_eq_left hx.2]; field_simp; ring)
      (fun x hx => by rw [h1, ite_eq_right (not_le.mpr hx.1)]; field_simp; ring)]
    ring
  · rw [b2, split_half h ha hw hb (A := 1/2) (B := 6 / w) (A' := -(1/2)) (B' := 6 / w)
      (fun x hx => by rw [h2, ite_eq_left hx.2]; field_simp; ring)
      (fun x hx => by rw [h2, ite_eq_right (not_le.mpr hx.1)]; field_simp; ring)]
    ring

/-- **The best line of a half** is that of the whole plus the step. -/
theorem rs_left (h : Nice f) (ha : 0 ≤ a) (hw : 0 < w) (hb : a + w ≤ 1) {x : ℝ}
    (hx : x ∈ Ioc a (a + w/2)) :
    rs f a w x = stp a w (b1 f a w) (b2 f a w) x + rs f a (w/2) x := by
  obtain ⟨e1, e2, e3, e4⟩ := moments h ha hw hb
  have hs : √(3:ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [stp_left hw hx, rs, rs, e1, e2, e3, e4]
  have e5 : 4 * √3 * (√3 * (4 / w) * (mo1 f (a + w/2) (w/2) - mo1 f a (w/2))) =
      48 / w * (mo1 f (a + w/2) (w/2) - mo1 f a (w/2)) := by
    linear_combination (16 / w * (mo1 f (a + w/2) (w/2) - mo1 f a (w/2))) * hs
  rw [e5]
  field_simp; ring

theorem rs_right (h : Nice f) (ha : 0 ≤ a) (hw : 0 < w) (hb : a + w ≤ 1) {x : ℝ}
    (hx : x ∈ Ioc (a + w/2) (a + w/2 + w/2)) :
    rs f a w x = stp a w (b1 f a w) (b2 f a w) x + rs f (a + w/2) (w/2) x := by
  obtain ⟨e1, e2, e3, e4⟩ := moments h ha hw hb
  have hs : √(3:ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [stp_right hw hx, rs, rs, e1, e2, e3, e4]
  have e5 : 4 * √3 * (√3 * (4 / w) * (mo1 f (a + w/2) (w/2) - mo1 f a (w/2))) =
      48 / w * (mo1 f (a + w/2) (w/2) - mo1 f a (w/2)) := by
    linear_combination (16 / w * (mo1 f (a + w/2) (w/2) - mo1 f a (w/2))) * hs
  rw [e5]
  field_simp; ring

/-- The sum of the steps with coefficients C over d levels. -/
def det (C : ℝ → ℝ → ℝ × ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 0
  | d+1, a, w, x => stp a w (C a w).1 (C a w).2 x +
      if x ≤ a + w/2 then det C d a (w/2) x else det C d (a + w/2) (w/2) x

/-- The sum of e over the parts of d levels, and of b over those of the last one. -/
def tr {α : Type*} [Add α] (e b : ℝ → ℝ → α) : ℕ → ℝ → ℝ → α
  | 0, a, w => b a w
  | d+1, a, w => e a w + tr e b d a (w/2) + tr e b d (a + w/2) (w/2)

/-- The squared error of the step with coefficients C. -/
def gap (f : ℝ → ℝ) (C : ℝ → ℝ → ℝ × ℝ) (a w : ℝ) : ℝ :=
  (((C a w).1 - b1 f a w) ^ 2 + ((C a w).2 - b2 f a w) ^ 2) / w

/-- **The error is a sum over all parts.** -/
theorem det_error (h : Nice f) (C : ℝ → ℝ → ℝ × ℝ) : ∀ (d : ℕ) {a w : ℝ}, 0 ≤ a → 0 < w →
    a + w ≤ 1 → Perp (fun x => det C d a w x - rs f a w x) a w ∧
      ∫ x in a..(a+w), (det C d a w x - rs f a w x) ^ 2 = tr (gap f C) (rss f) d a w
  | 0, a, w, ha, hw, hb => by
      obtain ⟨i1, i2, i3, i4⟩ := rs_perp h ha hw hb
      simp only [det, zero_sub, tr, neg_sq]
      exact ⟨⟨i1.neg, by simpa only [neg_sq] using i2, by simp [i3], by simp [neg_mul, i4]⟩, rfl⟩
  | d+1, a, w, ha, hw, hb => by
      obtain ⟨p1, q1⟩ := det_error h C d ha (half_pos hw) (by linarith)
      obtain ⟨p2, q2⟩ := det_error h C d (a := a + w/2) (by linarith) (half_pos hw) (by linarith)
      have := perp_node (u := fun x => det C (d+1) a w x - rs f a w x)
        (α := (C a w).1 - b1 f a w) (β := (C a w).2 - b2 f a w) hw p1 p2 (fun x hx => by
          simp only [det, ite_eq_left hx.2, rs_left h ha hw hb hx]; unfold stp; ring) (fun x hx => by
          simp only [det, ite_eq_right (not_le.mpr hx.1), rs_right h ha hw hb hx]; unfold stp; ring)
      rw [q1, q2] at this
      exact this

/-- The step of f is at most its distance from any line. -/
theorem step_le (h : Nice f) (ha : 0 ≤ a) (hw : 0 < w) (hb : a + w ≤ 1) :
    (b1 f a w ^ 2 + b2 f a w ^ 2) / w ≤ lineErr f a (a+w) := by
  refine le_trans ?_ (rss_le h ha hw hb)
  have p1 := rs_perp h ha (half_pos hw) (by linarith)
  have p2 := rs_perp h (a := a + w/2) (by linarith) (half_pos hw) (by linarith)
  have := (perp_node hw p1 p2 (fun x hx => rs_left h ha hw hb hx)
    fun x hx => rs_right h ha hw hb hx).2
  rw [rss, this]
  have j1 : 0 ≤ ∫ x in a..(a + w/2), rs f a (w/2) x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have j2 : 0 ≤ ∫ x in (a + w/2)..(a + w/2 + w/2), rs f (a + w/2) (w/2) x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  linarith

end OracleCount.SquareRisk.Pilot
