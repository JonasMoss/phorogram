module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Replacing the central knots by one common knot

The local deterministic comparison of oracle/notes/ratio-one-general.md, §3,
Lemma 1, item 4, using the constants of oracle/notes/mean-constant.md, §4,
Lemma 5. The lengths and heights are in the normalized coordinates of those
notes. The probabilistic construction of the event and the preliminary
bounds on the neighbours are separate from this comparison.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The target is expressed in distance from the fixed outer endpoint,
on the right as well as on the left. -/
def average (q : ℝ → ℝ) (l : ℝ) : ℝ := (∫ x in (0:ℝ)..l, q x) / l

def bias (q : ℝ → ℝ) (l : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..l, (q x - average q l)^2

private theorem bias_min {q : ℝ → ℝ} (hq : Continuous q) {l : ℝ} (hl : 0 < l)
    (z : ℝ) : bias q l ≤ ∫ x in (0:ℝ)..l, (q x - z)^2 := by
  let u := average q l
  have eq : (∫ x in (0:ℝ)..l, q x - u) = 0 := by
    rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    unfold u average
    field_simp
    ring
  have h : Continuous (fun x => q x - u) := hq.sub continuous_const
  have decomp (x : ℝ) :
      (q x - z)^2 = (q x - u)^2 + (2*(u-z)) * (q x - u) + (u-z)^2 := by ring
  simp_rw [decomp]
  have g : Continuous (fun x => 2*(u-z) * (q x - u)) := continuous_const.mul h
  erw [intervalIntegral.integral_add (((h.pow 2).add g).intervalIntegrable _ _)
       intervalIntegrable_const,
      intervalIntegral.integral_add ((h.pow 2).intervalIntegrable _ _)
       (g.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, eq, mul_zero, add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg hl.le (sq_nonneg _))

/-- Varying the width changes the actual integrated squared bias by at most
twice the change of width. The oscillation condition follows from a Lipschitz
bound of 11/10 at widths up to 5/4. -/
theorem bias_move {q : ℝ → ℝ} (hq : Continuous q)
    {l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (osc : ∀ x ∈ Icc 0 (max l m), ∀ y ∈ Icc 0 (max l m), |q x - q y| ≤ 11/8) :
    bias q m ≤ bias q l + 2 * |m-l| := by
  have bnd (x : ℝ) (hx : x ∈ uIoc l m) : ‖(q x - average q l)^2‖ ≤ (2:ℝ) := by
    have hx' : x ∈ Icc 0 (max l m) := ⟨lt_trans (lt_min hl hm) hx.1 |>.le, hx.2⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y => q x - q y) (a := 0) (b := l) (C := 11/8) (by
        intro y hy
        rw [uIoc_of_le hl.le] at hy
        rw [Real.norm_eq_abs]
        exact osc x hx' y ⟨hy.1.le, hy.2.trans (le_max_left _ _)⟩)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hq.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos hl] at h
    have hu : |q x - average q l| ≤ 11/8 := by
      rw [← mul_le_mul_iff_left₀ hl, ← abs_of_pos hl, ← abs_mul]
      rw [abs_of_pos hl, mul_comm _ l, mul_sub, show l * average q l = ∫ y in (0:ℝ)..l, q y by
        unfold average; field_simp]
      exact h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hu
    nlinarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const bnd
  rw [Real.norm_eq_abs] at h
  have g := ((hq.sub (continuous_const (y := average q l))).pow 2)
  refine (bias_min hq hm (average q l)).trans ?_
  erw [← intervalIntegral.integral_add_adjacent_intervals
    (g.intervalIntegrable 0 l) (g.intervalIntegrable l m)]
  exact add_le_add_right (le_trans (le_abs_self _) h) _

/-- A tangent plane to the perspective of the square controls *both*
the change of endpoint height and the change of width. -/
private theorem tangent {x z l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    z^2/m + 2*(z/m)*(x-z) - (z/m)^2*(l-m) ≤ x^2/l := by
  apply sub_nonneg.mp
  rw [show x^2/l - (z^2/m + 2*(z/m)*(x-z) - (z/m)^2*(l-m)) =
      (x-l*(z/m))^2/l by field_simp; ring]
  exact div_nonneg (sq_nonneg _) hl.le

theorem noise_move {x z l m r : ℝ} (hl : 0 < l)
    (hm : 1/4 ≤ m) (hM : m ≤ 5/4) (hr : 0 ≤ r) (hw : l-m ≤ r)
    (hz : 49/10000000 ≤ z) (hZ : z ≤ 1/100)
    (hx : 290000 * r ≤ x-z) :
    z^2/m + 9/4 * r ≤ x^2/l := by
  have hm' : 0 < m := by linarith
  have h₁ : 39/10000000 ≤ z/m := (le_div_iff₀ hm').mpr (by linarith)
  have h₂ : z/m ≤ 1/25 := (div_le_iff₀ hm').mpr (by linarith)
  have h₃ : 0 ≤ z/m := by linarith
  have h₄ := mul_le_mul h₁ hx (by linarith) h₃
  have h₅ := mul_le_mul_of_nonneg_left hw (sq_nonneg (z/m))
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₃ h₂ 2) hr
  linarith only [hr, h₄, h₅, h₆, tangent (x:=x) (z:=z) hl hm']

/-- Bin cost without the per-bin price. The increment of Y-D is taken
from the fixed endpoint a to the moving one c, even on the right. -/
def edge (Y D q : ℝ → ℝ) (a c : ℝ) : ℝ :=
  (Y c - Y a - (D c - D a))^2 / |c-a| + bias q |c-a|

/-- Hypotheses at one side of the spike after the preliminary comparisons.
Here t is the tip, c the first or last interior knot, and a its exterior
neighbour. D is the drift after removal of its affine part. -/
structure Flank (Y D q : ℝ → ℝ) (t a c : ℝ) : Prop where
  target : Continuous q
  osc : ∀ x ∈ Icc 0 (max |c-a| |t-a|), ∀ y ∈ Icc 0 (max |c-a| |t-a|),
    |q x - q y| ≤ 11/8
  width : 0 < |c-a|
  lo : 1/4 ≤ |t-a|
  hi : |t-a| ≤ 5/4
  cone : Y t + 300000 * |c-t| ≤ Y c
  tipLo : 1/100000 ≤ Y t
  tipHi : Y t ≤ 2/100000
  anchorLo : -(1/100000) ≤ Y a
  anchorHi : Y a ≤ Y t / 2
  drift : |D t - D a| ≤ 1/10000000
  driftMove : |D c - D t| ≤ |c-t|

theorem Flank.move {Y D q : ℝ → ℝ} {t a c : ℝ} (h : Flank Y D q t a c) :
    edge Y D q a t + (1/4) * |c-t| ≤ edge Y D q a c := by
  have bw : abs (|t-a| - |c-a|) ≤ |c-t| := by
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [sub_sub_sub_cancel_right, abs_sub_comm]
  have hb := bias_move h.target h.width (by linarith [h.lo]) h.osc
  obtain ⟨d₁,d₂⟩ := abs_le.mp h.drift
  have hD := (abs_le.mp h.driftMove).2
  have hn := noise_move (x := Y c - Y a - (D c - D a)) (z := Y t - Y a - (D t - D a))
    h.width h.lo h.hi (abs_nonneg (c-t)) (abs_sub_le_iff.mp bw).2
    (by linarith [h.tipLo, h.anchorHi]) (by linarith [h.tipHi, h.anchorLo])
    (by linarith [h.cone, abs_nonneg (c-t)])
  unfold edge
  linarith only [hn, hb, bw]

/-- All the affected bins, including the two exterior ones. c 0,...,c k
are the knots in the spike. The interior targets are in the coordinates
of their respective bins. -/
def localCost (Y D ql qr : ℝ → ℝ) (a b price : ℝ) (c : ℕ → ℝ) (k : ℕ)
    (q : ℕ → ℝ → ℝ) : ℝ :=
  edge Y D ql a (c 0) + edge Y D qr b (c k) + (2 + k) * price +
    ∑ i ∈ Finset.range k, edge Y D (q i) (c i) (c (i+1))

private theorem edge_nonneg (Y D q : ℝ → ℝ) (a c : ℝ) : 0 ≤ edge Y D q a c := by
  apply add_nonneg (div_nonneg (sq_nonneg _) (abs_nonneg _))
  exact intervalIntegral.integral_nonneg (abs_nonneg _) (fun _ _ => sq_nonneg _)

private theorem knot_span {mesh : ℝ} {c : ℕ → ℝ} {k : ℕ}
    (sep : ∀ i < k, mesh ≤ c (i+1) - c i) : (k:ℝ) * mesh ≤ c k - c 0 := by
  calc
    _ = ∑ _i ∈ Finset.range k, mesh := by simp
    _ ≤ ∑ i ∈ Finset.range k, (c (i+1)-c i) :=
      Finset.sum_le_sum fun i hi => sep i (Finset.mem_range.mp hi)
    _ = _ := Finset.sum_range_sub c k

/-- A negative price may cost at most one eighth of the mesh per removed
knot. In the note this follows from β₀ λ^(-1/5) ≤ 1/8. -/
theorem replacement_bound {Y D ql qr : ℝ → ℝ} {a b t price mesh : ℝ}
    {c : ℕ → ℝ} {k : ℕ} (q : ℕ → ℝ → ℝ)
    (hl : Flank Y D ql t a (c 0)) (hr : Flank Y D qr t b (c k))
    (sep : ∀ i < k, mesh ≤ c (i+1) - c i)
    (hp : -(mesh/8) ≤ price) :
    edge Y D ql a t + edge Y D qr b t + 2*price +
      (|c 0-t| + |c k-t|)/8 ≤ localCost Y D ql qr a b price c k q := by
  have span := knot_span sep
  unfold localCost
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ => edge_nonneg ..)
  linarith only [hl.move, hr.move, span, le_abs_self (c k-t), neg_le_abs (c 0-t),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) k)]

/-- If collapsing all central knots to t cannot improve the objective,
there was already exactly one central knot and it was t. Thus it suffices
to test this one competitor, regardless of how a minimizer breaks ties. -/
theorem exact_replacement {Y D ql qr : ℝ → ℝ} {a b t price mesh : ℝ}
    {c : ℕ → ℝ} {k : ℕ} {q : ℕ → ℝ → ℝ}
    (hl : Flank Y D ql t a (c 0)) (hr : Flank Y D qr t b (c k))
    (hm : 0 < mesh) (sep : ∀ i < k, mesh ≤ c (i+1) - c i)
    (hp : -(mesh/8) ≤ price)
    (opt : localCost Y D ql qr a b price c k q ≤
      edge Y D ql a t + edge Y D qr b t + 2*price) :
    k = 0 ∧ c 0 = t := by
  have bound := replacement_bound q hl hr sep hp
  have left : c 0 = t := sub_eq_zero.mp (abs_eq_zero.mp (by
    linarith only [bound, opt, abs_nonneg (c 0-t), abs_nonneg (c k-t)]))
  have right : c k = t := sub_eq_zero.mp (abs_eq_zero.mp (by
    linarith only [bound, opt, abs_nonneg (c 0-t), abs_nonneg (c k-t)]))
  refine ⟨?_, left⟩
  by_contra bad
  have span := knot_span sep
  have h := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero bad)) hm
  linarith only [span, left, right, h]

end OracleCount.GridCone
