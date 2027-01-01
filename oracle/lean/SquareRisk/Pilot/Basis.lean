module

public import SquareRisk.Interface

/-! # Lines on a piece and on its halves

On the piece (a,a+w], `h1 a w` and `h2 a w` are linear on each half and orthogonal to all lines
and to each other. Their mean square is 1. `stp a w α β` is the step with the coefficients α, β.

* `Perp g a w`: g is orthogonal to the lines on the piece.
* `rs f a w`: f minus its best line. `rss` is its squared norm.
* `rs_node`: on a half, the best line of the half differs from that of the whole by a step.
* `perp_node`: Pythagoras for a piece and its halves. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SquareRisk.Pilot
variable {f g u : ℝ → ℝ} {a w A B : ℝ}

/-- g is square integrable on the piece and orthogonal to all lines. -/
structure Perp (g : ℝ → ℝ) (a w : ℝ) : Prop where
  int : IntervalIntegrable g volume a (a+w)
  sq : IntervalIntegrable (fun x => g x ^ 2) volume a (a+w)
  zero : ∫ x in a..(a+w), g x = 0
  one : ∫ x in a..(a+w), g x * (x - (a + w/2)) = 0

/-- The facts about a function that is a line plus an orthogonal part. -/
theorem Perp.line (h : Perp g a w) (hw : 0 ≤ w)
    (hu : ∀ x ∈ Ioc a (a+w), u x = A + B * (x - (a + w/2)) + g x) :
    IntervalIntegrable u volume a (a+w) ∧ IntervalIntegrable (fun x => u x ^ 2) volume a (a+w) ∧
    ∫ x in a..(a+w), u x = A * w ∧ ∫ x in a..(a+w), u x * (x - (a + w/2)) = B * w ^ 3 / 12 ∧
    ∫ x in a..(a+w), u x ^ 2 = A ^ 2 * w + B ^ 2 * w ^ 3 / 12 + ∫ x in a..(a+w), g x ^ 2 := by
  set m := a + w/2 with hm
  have hI : uIoc a (a+w) = Ioc a (a+w) := uIoc_of_le (by linarith)
  have c0 : ∀ {v : ℝ → ℝ}, Continuous v → IntervalIntegrable v volume a (a+w) := fun hv =>
    hv.intervalIntegrable _ _
  have c1 := c0 (v := fun x => A + B * (x - m)) (by fun_prop)
  have c2 := c0 (v := fun x => x - m) (by fun_prop)
  have c3 := c0 (v := fun x => (x - m) ^ 2) (by fun_prop)
  have i1 : IntervalIntegrable (fun x => g x * (x - m)) volume a (a+w) :=
    h.int.mul_continuousOn (by fun_prop)
  have m0 := JumpRisk.moment0 (a := a) (w := w)
  have m2 := JumpRisk.moment2 (a := a) (w := w)
  rw [← hm] at m0 m2
  have z0 := h.zero
  have z1 := h.one
  rw [← hm] at z1
  have e1 : EqOn (fun x => A + B * (x - m) + g x) u (uIoc a (a+w)) := fun x hx =>
    (hu x (hI ▸ hx)).symm
  have e2 : EqOn (fun x => A ^ 2 + 2 * A * B * (x - m) + B ^ 2 * (x - m) ^ 2 + 2 * A * g x +
      2 * B * (g x * (x - m)) + g x ^ 2) (fun x => u x ^ 2) (uIoc a (a+w)) := fun x hx => by
    simp only [hu x (hI ▸ hx)]; ring
  have e3 : EqOn (fun x => A * (x - m) + B * (x - m) ^ 2 + g x * (x - m))
      (fun x => u x * (x - m)) (uIoc a (a+w)) := fun x hx => by
    simp only [hu x (hI ▸ hx)]; ring
  have j1 := ((intervalIntegrable_const (c := A ^ 2) (μ := volume) (a := a) (b := a+w)).add
    (c2.const_mul (2 * A * B)))
  have j2 := j1.add (c3.const_mul (B ^ 2))
  have j3 := j2.add (h.int.const_mul (2 * A))
  have j4 := j3.add (i1.const_mul (2 * B))
  refine ⟨(c1.add h.int).congr e1, (j4.add h.sq).congr e2, ?_, ?_, ?_⟩
  · rw [← intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e1 hx),
      intervalIntegral.integral_add c1 h.int, z0,
      intervalIntegral.integral_add intervalIntegrable_const (c2.const_mul B),
      intervalIntegral.integral_const_mul, m0]
    simp; ring
  · rw [← intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e3 hx),
      intervalIntegral.integral_add ((c2.const_mul A).add (c3.const_mul B)) i1, z1,
      intervalIntegral.integral_add (c2.const_mul A) (c3.const_mul B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, m0, m2]
    ring
  · rw [← intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => e2 hx),
      intervalIntegral.integral_add j4 h.sq, intervalIntegral.integral_add j3 (i1.const_mul _),
      intervalIntegral.integral_add j2 (h.int.const_mul _),
      intervalIntegral.integral_add j1 (c3.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (c2.const_mul _)]
    simp only [intervalIntegral.integral_const_mul, z0, z1, m0, m2, intervalIntegral.integral_const,
      smul_eq_mul]
    ring

/-- The even function of the step. -/
def h1 (a w x : ℝ) : ℝ :=
  √3 * (if x ≤ a + w/2 then -(4 * (x - (a + w/2)) / w) - 1 else 4 * (x - (a + w/2)) / w - 1)

/-- The odd function of the step. -/
def h2 (a w x : ℝ) : ℝ :=
  if x ≤ a + w/2 then 6 * (x - (a + w/2)) / w + 2 else 6 * (x - (a + w/2)) / w - 2

/-- The step with the coefficients α and β. -/
def stp (a w α β x : ℝ) : ℝ := (α * h1 a w x + β * h2 a w x) / w

theorem stp_left {α β x : ℝ} (hw : 0 < w) (hx : x ∈ Ioc a (a + w/2)) :
    stp a w α β x = β / (2 * w) + (6 * β - 4 * √3 * α) / w ^ 2 * (x - (a + w/2/2)) := by
  rw [stp, h1, h2, ite_eq_left hx.2, ite_eq_left hx.2]; field_simp; ring

theorem stp_right {α β x : ℝ} (hw : 0 < w) (hx : x ∈ Ioc (a + w/2) (a + w/2 + w/2)) :
    stp a w α β x = -β / (2 * w) + (6 * β + 4 * √3 * α) / w ^ 2 * (x - (a + w/2 + w/2/2)) := by
  rw [stp, h1, h2, ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.1)]
  field_simp; ring

/-- **Pythagoras for a piece and its halves.** -/
theorem perp_node {l r : ℝ → ℝ} {α β : ℝ} (hw : 0 < w) (hl : Perp l a (w/2))
    (hr : Perp r (a + w/2) (w/2)) (h3 : ∀ x ∈ Ioc a (a + w/2), u x = stp a w α β x + l x)
    (h4 : ∀ x ∈ Ioc (a + w/2) (a + w/2 + w/2), u x = stp a w α β x + r x) :
    Perp u a w ∧ ∫ x in a..(a+w), u x ^ 2 = (α ^ 2 + β ^ 2) / w +
      (∫ x in a..(a + w/2), l x ^ 2) + ∫ x in (a + w/2)..(a + w/2 + w/2), r x ^ 2 := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hl.line (half_pos hw).le (u := u) (A := β / (2 * w))
    (B := (6 * β - 4 * √3 * α) / w ^ 2) fun x hx => by
    rw [h3 x hx, stp_left hw hx]
  obtain ⟨r1, r2, r3, r4, r5⟩ := hr.line (half_pos hw).le (u := u) (A := -β / (2 * w))
    (B := (6 * β + 4 * √3 * α) / w ^ 2) fun x hx => by
    rw [h4 x hx, stp_right hw hx]
  have e : a + w/2 + w/2 = a + w := by ring
  have h0 : ∀ {b c : ℝ} {v : ℝ → ℝ}, IntervalIntegrable v volume b c → ∀ d,
      IntervalIntegrable (fun x => v x * (x - d)) volume b c := fun h d =>
    h.mul_continuousOn (by fun_prop)
  have hs : √(3:ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [e] at r1 r2
  have l6 : ∫ x in a..(a + w/2), u x * (x - (a + w/2)) =
      (∫ x in a..(a + w/2), u x * (x - (a + w/2/2))) - w/4 * ∫ x in a..(a + w/2), u x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (h0 l1 _) (l1.const_mul _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have r6 : ∫ x in (a + w/2)..(a + w), u x * (x - (a + w/2)) =
      (∫ x in (a + w/2)..(a + w), u x * (x - (a + w/2 + w/2/2))) +
        w/4 * ∫ x in (a + w/2)..(a + w), u x := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h0 r1 _) (r1.const_mul _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [e] at r3 r4 r5 ⊢
  refine ⟨⟨l1.trans r1, l2.trans r2, ?_, ?_⟩, ?_⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals l1 r1, l3, r3]; ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals (h0 l1 _) (h0 r1 _), l6, r6, l4, r4,
      l3, r3]
    field_simp; ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals l2 r2, l5, r5]
    field_simp
    ring_nf
    rw [hs]; ring

/-- f and its square are integrable on all pieces of [0,1]. -/
def Nice (f : ℝ → ℝ) : Prop := ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
  IntervalIntegrable f volume a b ∧ IntervalIntegrable (fun x => f x ^ 2) volume a b

/-- The moments of f on a piece. -/
def mo0 (f : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ x in a..(a+w), f x
def mo1 (f : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ x in a..(a+w), f x * (x - (a + w/2))

/-- f minus its best line on the piece. -/
def rs (f : ℝ → ℝ) (a w x : ℝ) : ℝ :=
  f x - (mo0 f a w / w + 12 / w ^ 3 * mo1 f a w * (x - (a + w/2)))

/-- The squared error of the best line. -/
def rss (f : ℝ → ℝ) (a w : ℝ) : ℝ := ∫ x in a..(a+w), rs f a w x ^ 2

theorem rs_perp (h : Nice f) (ha : 0 ≤ a) (hw : 0 < w) (h1 : a + w ≤ 1) : Perp (rs f a w) a w := by
  obtain ⟨i1, i2⟩ := h a (a+w) ha (by linarith) h1
  set m := a + w/2 with hm
  set A := mo0 f a w / w
  set B := 12 / w ^ 3 * mo1 f a w
  have c0 : ∀ {v : ℝ → ℝ}, Continuous v → IntervalIntegrable v volume a (a+w) := fun hv =>
    hv.intervalIntegrable _ _
  have c1 := c0 (v := fun x => A + B * (x - m)) (by fun_prop)
  have c2 := c0 (v := fun x => x - m) (by fun_prop)
  have c3 := c0 (v := fun x => (x - m) ^ 2) (by fun_prop)
  have i3 : IntervalIntegrable (fun x => f x * (x - m)) volume a (a+w) :=
    i1.mul_continuousOn (by fun_prop)
  have i4 : IntervalIntegrable (fun x => f x * (A + B * (x - m))) volume a (a+w) :=
    i1.mul_continuousOn (by fun_prop)
  have m0 := JumpRisk.moment0 (a := a) (w := w)
  have m2 := JumpRisk.moment2 (a := a) (w := w)
  rw [← hm] at m0 m2
  refine ⟨i1.sub c1, ?_, ?_, ?_⟩
  · have := (i2.sub (i4.const_mul 2)).add (c0 (v := fun x => (A + B * (x - m)) ^ 2) (by fun_prop))
    refine this.congr fun x _ => ?_
    simp only [rs]; ring
  · simp only [rs]
    rw [intervalIntegral.integral_sub i1 c1,
      intervalIntegral.integral_add intervalIntegrable_const (c2.const_mul B),
      intervalIntegral.integral_const_mul, m0]
    change mo0 f a w - _ = 0
    simp only [intervalIntegral.integral_const, smul_eq_mul, A]; field_simp; ring
  · have e : ∀ x, rs f a w x * (x - m) = f x * (x - m) - (A * (x - m) + B * (x - m) ^ 2) :=
      fun x => by simp only [rs]; ring
    rw [← hm]; simp only [e]
    rw [intervalIntegral.integral_sub i3 ((c2.const_mul A).add (c3.const_mul B)),
      intervalIntegral.integral_add (c2.const_mul A) (c3.const_mul B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, m0, m2]
    change mo1 f a w - _ = 0
    simp only [B]; field_simp; ring

/-- **The best line** is at least as good as every other one. -/
theorem rss_le (h : Nice f) (ha : 0 ≤ a) (hw : 0 < w) (h1 : a + w ≤ 1) :
    rss f a w ≤ lineErr f a (a+w) := by
  refine le_ciInf fun c => ?_
  obtain ⟨-, -, -, -, h5⟩ := (rs_perp h ha hw h1).line hw.le
    (u := fun y => f y - c.1 - c.2 * y)
    (A := mo0 f a w / w - c.1 - c.2 * (a + w/2)) (B := 12 / w ^ 3 * mo1 f a w - c.2)
    fun x _ => by simp only [rs]; ring
  rw [h5, rss]
  have : 0 ≤ (mo0 f a w / w - c.1 - c.2 * (a + w/2)) ^ 2 * w := by positivity
  have : 0 ≤ (12 / w ^ 3 * mo1 f a w - c.2) ^ 2 * w ^ 3 / 12 := by positivity
  linarith

end OracleCount.SquareRisk.Pilot
