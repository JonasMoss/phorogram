module

public import LinearZero.RampBin

/-!
# A stable exclusion test for the ramp

Given an optimal occupied bin, a smaller trial bin ending at the same point
cannot start at an admissible knot even with a small error in its predicted width.
The strict inequalities matter when the oracle has several minimizers.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Scan
open FreeCuts Rigid

variable {n : ℕ} {X : Fin n → ℝ} {a b c z : Knot} {u v : List Knot}

/-- Height increments are bounded by twice the combined width. -/
theorem increment (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: b :: c :: v)) :
    height n a b ≤ height n b c ∧ height n b c - height n a b ≤ 2 * (c.1 - a.1) := by
  have ho' : IsOptimal ramp X ((u ++ [a]) ++ b :: c :: v) := by simpa using ho
  obtain ⟨h0,h1,_,_⟩ := step ho.1
  obtain ⟨_,h2,h3,_⟩ := step ho'.1
  have hc := cut_ramp hn h0 h1 h2 h3
  have hl := ho.2 _ ho.1.remove
  rw [loss_insert] at hl
  have hw := sub_pos.mpr (h1.trans h2)
  have hp := div_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) hw
  have hprod : 0 ≤ (height n b c - height n a b) *
      (2 * (c.1 - a.1) - (height n b c - height n a b)) :=
    nonneg_of_mul_nonneg_right (hc ▸ (show 0 ≤ binLoss ramp n a c -
      (binLoss ramp n a b + binLoss ramp n b c) by linarith)) hp
  constructor <;> nlinarith

private theorem remaining (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: b :: v)) :
    height n a b * (1 - a.1) ≤ 1 - (a.2 : ℝ) / n := by
  induction v generalizing a b u with
  | nil =>
    have hb : b = (1,n) := by simpa using ho.1.last
    obtain ⟨_,lt,_,_⟩ := step ho.1
    subst b
    simpa [div_self (show (n : ℝ) ≠ 0 by positivity)] using (height_mul hn lt).le
  | cons c v ih =>
    obtain ⟨_,lt,hb,_⟩ := step ho.1
    have hs := ih (u := u ++ [a]) (a := b) (b := c) (by simpa using ho)
    have hl := mul_le_mul_of_nonneg_right (increment hn ho).1 (sub_nonneg.mpr hb)
    linarith [height_mul hn lt]

theorem height_bound (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: b :: v)) :
    height n a b ≤ 5 := by
  suffices height n a b ≤ 1 + 2 * (a.1 + b.1) by
    obtain ⟨_,hab,hb,_⟩ := step ho.1
    linarith
  induction u using List.reverseRecOn generalizing a b v with
  | nil =>
    have ha : a = (0,0) := by simpa using ho.1.first
    subst a
    have h := remaining hn ho
    obtain ⟨_,hb,_,_⟩ := step ho.1
    simp only [Nat.cast_zero, zero_div, sub_zero, mul_one, zero_add] at h hb ⊢
    linarith
  | append_singleton u c ih =>
    have h' : IsOptimal ramp X (u ++ c :: a :: b :: v) := by simpa using ho
    linarith [(increment hn h').2, ih h']

/-- Error tolerance for the squared height. -/
def mesh (n : ℕ) : ℝ := (1 / (n : ℝ)) ^ 2 / 16

/-- Both factors governing the gain of a split have a uniform lower
bound at the predicted width `t`, after scaling by `g²`. -/
theorem margins {g h w t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hg : h < g)
    (he : g ^ 2 - h ^ 2 = 2 * (h*w - g*t)) :
    g*t * (h*w - g*t) ≤ g^2 * (g*t - h*t) ∧
    g*t * (h*w - g*t) ≤ g^2 * (2*t*(w-t) - (g*t - h*t)) := by
  have hg0 := hh.trans hg
  have hp : g*t * (h*w - g*t) ≤ g^2 * (g*t - h*t) := by
    have e : h*w - g*t ≤ g*(g-h) := by nlinarith [sq_nonneg (g-h)]
    convert mul_le_mul_of_nonneg_left e (mul_nonneg hg0.le ht) using 1
    ring
  have e : g-h ≤ w-t := by
    apply le_of_mul_le_mul_left _ hh
    nlinarith [sq_nonneg (g-h), mul_nonneg (sub_nonneg.mpr hg.le) ht]
  refine ⟨hp, hp.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
  nlinarith [mul_le_mul_of_nonneg_left e ht]

private theorem robust {g h w t d : ℝ}
    (hh : 0 < h) (h5 : h ≤ 5) (ht : 0 ≤ t) (htw : t ≤ w) (hw : w ≤ 1)
    (hg : h < g) (he : g ^ 2 - h ^ 2 = 2 * (h*w - g*t))
    (her : g^2 * |d-t| ≤ g*t * (h*w - g*t) / 16) (he1 : |d-t| ≤ 1/16)
    (hm : 0 < g*t * (h*w - g*t)) :
    0 < g*t - h*d ∧ g*t - h*d < 2*d*(w-d) := by
  obtain ⟨m1,m2⟩ := margins hh ht hg he
  have g2 := sq_pos_of_pos (hh.trans hg)
  have p : 8 * |d-t| < g*t - h*t := by
    apply lt_of_mul_lt_mul_left _ g2.le
    linarith
  have r : 8 * |d-t| < 2*t*(w-t) - (g*t - h*t) := by
    apply lt_of_mul_lt_mul_left _ g2.le
    linarith
  obtain ⟨hl,hu⟩ := abs_le.mp he1
  have e1 : |h * (d-t)| ≤ 8 * |d-t| := by
    rw [abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have e2 : |(2*(w-d-t)+h) * (d-t)| ≤ 8 * |d-t| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _)
  constructor <;> linarith [(abs_le.mp e1).2, (abs_le.mp e2).1]


/-- Share of observations in a bin, indexed by cumulative counts. -/
def share (n i j : ℕ) : ℝ := (j : ℝ) / n - (i : ℝ) / n

theorem share_lb (hn : 0 < n) {i j : ℕ} (h : i < j) : 1 / (n : ℝ) ≤ share n i j := by
  unfold share
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  linarith

theorem height_lb (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: b :: v))
    (ha : a.2 < b.2) : 1 / (n : ℝ) ≤ height n a b := by
  obtain ⟨h0,lt,h1,_⟩ := step ho.1
  have e : height n a b * (b.1-a.1) = share n a.2 b.2 := height_mul hn lt
  have hp := height_pos hn lt ha
  nlinarith [share_lb hn ha, mul_nonneg hp.le (show 0 ≤ 1-(b.1-a.1) by linarith)]

private theorem cannot_split (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: b :: v))
    (hz : z ∈ allowed X)
    (hD : 0 < share n z.2 b.2 - height n a b * (b.1-z.1))
    (hJ : share n z.2 b.2 - height n a b * (b.1-z.1) <
      2*(b.1-z.1)*((b.1-a.1)-(b.1-z.1))) : False := by
  obtain ⟨_,hab,_,_⟩ := step ho.1
  have hp : 0 < (b.1-z.1)*(z.1-a.1) := by linarith
  obtain ⟨hz1,hz2⟩ : a.1 < z.1 ∧ z.1 < b.1 := by
    rcases (mul_pos_iff.mp hp) with ht|ht <;> constructor <;> linarith [ht.1,ht.2]
  have hc := no_cut hn ho hz1 hz2 hz
  have e : (height n z b - height n a z) * ((b.1-z.1)*(z.1-a.1)) =
      (share n z.2 b.2 - height n a b * (b.1-z.1)) * (b.1-a.1) := by
    unfold share
    linear_combination (z.1-a.1) * height_mul hn hz2 -
      (b.1-z.1) * height_mul hn hz1 + (b.1-z.1) * height_mul hn hab
  have p1 : 0 < height n z b - height n a z :=
    pos_of_mul_pos_left (e.symm ▸ mul_pos hD (sub_pos.mpr hab)) hp.le
  have p2 : height n z b - height n a z < 2*(b.1-a.1) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [e]
    linarith only [mul_lt_mul_of_pos_right hJ (sub_pos.mpr hab)]
  exact (not_lt.mpr hc) (mul_pos p1 (sub_pos.mpr p2))

/-- If a trial bin takes a strictly smaller number of observations, no allowed
knot can lie in this closed error interval about the predicted start. -/
theorem exclude (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: b :: v))
    (hz : z ∈ allowed X) (ha : a.2 < z.2) (hb : z.2 < b.2)
    {g : ℝ} (hg : 0 < g) (he : g^2 - height n a b ^ 2 = 2 * share n a.2 z.2)
    (her : g^2 * |(b.1 - z.1) - share n z.2 b.2 / g| ≤ mesh n) : False := by
  obtain ⟨a0,lt,b1,_⟩ := step ho.1
  have h5 := height_bound hn ho
  have hh := height_pos hn lt (ha.trans hb)
  have pn : 0 < 1 / (n : ℝ) := by positivity
  have pq := share_lb hn ha
  have q := share_lb hn hb
  have hlt : height n a b < g := by nlinarith
  have eq : g*(share n z.2 b.2/g) = share n z.2 b.2 := mul_div_cancel₀ _ hg.ne'
  have ep : height n a b * (b.1-a.1) - g*(share n z.2 b.2/g) = share n a.2 z.2 := by
    rw [height_mul hn lt, eq]
    unfold share
    ring
  have htw : share n z.2 b.2 / g ≤ b.1-a.1 := by
    apply le_of_mul_le_mul_left _ hg
    linarith [mul_lt_mul_of_pos_right hlt (sub_pos.mpr lt)]
  have hge : (1 / (n : ℝ))^2 ≤ g^2 :=
    pow_le_pow_left₀ pn.le ((height_lb hn ho (ha.trans hb)).trans hlt.le) _
  have hq : (1 / (n : ℝ))^2 ≤ share n z.2 b.2 * share n a.2 z.2 := by
    rw [sq]
    exact mul_le_mul q pq pn.le (pn.le.trans q)
  unfold mesh at her
  have r := robust hh h5 (div_nonneg (pn.le.trans q) hg.le) htw (by linarith) hlt
    (by rw [ep]; exact he) (d := b.1-z.1)
    (by rw [ep,eq]; linarith)
    (by apply le_of_mul_le_mul_left _ (sq_pos_of_pos hg); linarith)
    (by rw [ep,eq]; exact mul_pos (pn.trans_le q) (pn.trans_le pq))
  rw [eq] at r
  exact cannot_split hn ho hz r.1 r.2

end LinearZero.Scan
