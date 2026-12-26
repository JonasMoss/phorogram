module

public import RegularSecond.Shared.Cells

/-! # Two grids at one point, and the mean distance to the integers

For x in a bin of the first grid, the part of that bin outside the bin of x in the second grid has
length at least $h(\|tx-\Delta\|-2|t|h')$, with $t=1/h'-1/h$ and Δ the difference of the origins in
units of the bin width. The mean of $\|tx-\Delta\|$ over an interval is at least
$c\min(1,|t|+\|\Delta\|)$. This is elementary: compare x with x + s. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

/-- The distance to the nearest integer. -/
def nd (x : ℝ) : ℝ := |x - round x|

theorem nd_nonneg (x : ℝ) : 0 ≤ nd x := abs_nonneg _
theorem nd_le (x : ℝ) (k : ℤ) : nd x ≤ |x - k| := round_le x k
theorem nd_half (x : ℝ) : nd x ≤ 1 / 2 := abs_sub_round x
theorem nd_le_abs (x : ℝ) : nd x ≤ |x| := by simpa using nd_le x 0

theorem nd_eq {x : ℝ} (h : |x| ≤ 1 / 2) : nd x = |x| := by
  refine le_antisymm (nd_le_abs x) ?_
  by_cases h0 : round x = 0
  · simp [nd, h0]
  · have h1 : (1:ℝ) ≤ |(round x : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 := abs_sub_abs_le_abs_sub (round x : ℝ) x
    rw [abs_sub_comm] at h2
    unfold nd; linarith

theorem nd_add (x y : ℝ) : nd (x + y) ≤ nd x + nd y := by
  have h := nd_le (x + y) (round x + round y)
  push_cast at h
  rw [show x + y - (round x + round y) = (x - round x) + (y - round y) by ring] at h
  exact h.trans (abs_add_le _ _)

theorem nd_neg (x : ℝ) : nd (-x) = nd x := by
  have h (x : ℝ) : nd (-x) ≤ nd x := by
    have := nd_le (-x) (-round x)
    push_cast at this
    rwa [show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg] at this
  exact le_antisymm (h x) (by simpa using h (-x))

theorem nd_sub (x y : ℝ) : nd (x - y) ≤ nd x + nd y := by
  rw [sub_eq_add_neg]; exact (nd_add _ _).trans (by rw [nd_neg])

theorem nd_add_int (x : ℝ) (k : ℤ) : nd (x + k) = nd x := by
  unfold nd; rw [round_add_intCast]; push_cast; congr 1; ring

theorem measurable_nd : Measurable nd := by
  unfold nd
  simp only [round_eq]
  exact (measurable_id.sub ((measurable_of_countable fun k : ℤ => (k:ℝ)).comp
    (measurable_id.add_const _).floor)).abs

theorem nd_integrable {t b u v : ℝ} : IntervalIntegrable (fun x => nd (t * x - b)) volume u v :=
  (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (measurable_nd.comp ((measurable_id.const_mul t).sub_const b)).aestronglyMeasurable
    (.of_forall fun x => by
      beta_reduce
      rw [Real.norm_of_nonneg (nd_nonneg _), norm_one]
      exact (nd_half _).trans (by norm_num))

theorem nd_shift {t b u v s : ℝ} (huv : u < v) (h0 : 0 ≤ s) (hs : s ≤ (v - u) / 2) :
    (v - u) / 4 * nd (t * s) ≤ ∫ x in u..v, nd (t * x - b) := by
  have h1 : ∫ x in u..(v - s), nd (t * x - b) ≤ ∫ x in u..v, nd (t * x - b) :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (.of_forall fun _ => nd_nonneg _) nd_integrable
  have h2 : ∫ x in u..(v - s), nd (t * (x + s) - b) ≤ ∫ x in u..v, nd (t * x - b) := by
    rw [intervalIntegral.integral_comp_add_right fun x => nd (t * x - b)]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (.of_forall fun _ => nd_nonneg _) nd_integrable
  have i1 : IntervalIntegrable (fun x => nd (t * (x + s) - b)) volume u (v - s) := by
    have := nd_integrable (t := t) (b := b - t * s) (u := u) (v := v - s)
    have e : (fun x => nd (t * (x + s) - b)) = fun x => nd (t * x - (b - t * s)) := by
      ext x; congr 1; ring
    rwa [e]
  have h3 : (v - s - u) * nd (t * s) ≤
      (∫ x in u..(v - s), nd (t * (x + s) - b)) + ∫ x in u..(v - s), nd (t * x - b) := by
    rw [← intervalIntegral.integral_add i1 nd_integrable]
    have := intervalIntegral.integral_mono_on (a := u) (b := v - s) (by linarith)
      (intervalIntegrable_const (c := nd (t * s))) (i1.add nd_integrable) fun x _ => by
        have := nd_sub (t * (x + s) - b) (t * x - b)
        rwa [show t * (x + s) - b - (t * x - b) = t * s by ring] at this
    simpa using this
  have h4 := nd_nonneg (t * s)
  nlinarith

/-- **Separation.** -/
theorem phase_lower {u v R : ℝ} (huv : u < v) (hR : 0 ≤ R) (hu : ∀ x ∈ Icc u v, |x| ≤ R) :
    ∃ c > (0:ℝ), ∀ t b : ℝ, c * min 1 (|t| + nd b) ≤ ∫ x in u..v, nd (t * x - b) := by
  set l := v - u with hl
  have hl0 : 0 < l := by linarith
  set D := 8 / l ^ 2 + 1 / l + 8 * R / l ^ 2
  have hD : 0 < D := by positivity
  refine ⟨min (l / 8) (1 / D), by positivity, fun t b => ?_⟩
  have hm : 0 ≤ min 1 (|t| + nd b) := by have := nd_nonneg b; positivity
  set P := ∫ x in u..v, nd (t * x - b)
  rcases le_or_gt (|t| * l) 1 with h | h
  · have h1 := nd_shift (t := t) (b := b) huv (s := l / 2) (by linarith) le_rfl
    have e : |t * (l / 2)| = |t| * l / 2 := by
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < l / 2)]; ring
    rw [nd_eq (by rw [e]; linarith), e] at h1
    have h2 : l * nd b ≤ P + |t| * R * l := by
      have := intervalIntegral.integral_mono_on huv.le (intervalIntegrable_const (c := nd b))
        ((nd_integrable (t := t) (b := b)).add (intervalIntegrable_const (c := |t| * R)))
        fun x hx => by
          have h3 := nd_sub (t * x) (t * x - b)
          rw [sub_sub_cancel] at h3
          have h4 : nd (t * x) ≤ |t| * R := by
            refine (nd_le_abs _).trans ?_
            rw [abs_mul]; gcongr; exact hu x hx
          linarith
      rw [intervalIntegral.integral_add nd_integrable intervalIntegrable_const] at this
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have h5 : |t| ≤ 8 / l ^ 2 * P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have h6 : nd b ≤ 1 / l * P + |t| * R := by
      rw [one_div, inv_mul_eq_div, ← sub_le_iff_le_add, le_div_iff₀ hl0]; linarith
    have h7 : |t| + nd b ≤ D * P := by
      calc _ ≤ 8 / l ^ 2 * P + (1 / l * P + 8 / l ^ 2 * P * R) := by
            have : |t| * R ≤ 8 / l ^ 2 * P * R := by gcongr
            linarith
        _ = _ := by simp only [D]; ring
    calc _ ≤ 1 / D * (|t| + nd b) := by
          gcongr
          exacts [min_le_right _ _, min_le_right _ _]
      _ ≤ 1 / D * (D * P) := by gcongr
      _ = P := by field_simp
  · have ht : 0 < |t| := by
      by_contra h0
      have : |t| = 0 := le_antisymm (not_lt.1 h0) (abs_nonneg _)
      rw [this] at h; linarith
    have h1 := nd_shift (t := t) (b := b) huv (s := 1 / (2 * |t|)) (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith)
    have e : |t * (1 / (2 * |t|))| = 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * |t|))]; field_simp
    rw [nd_eq e.le, e] at h1
    calc _ ≤ l / 8 * 1 := by gcongr; exacts [min_le_left _ _, min_le_left _ _]
      _ ≤ P := by linarith

/-- An interval in the bin of x that misses the bin of x in the other grid. -/
theorem exists_part {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') (a a' x : ℝ) : ∃ lo hi : ℝ,
    (∀ y ∈ Ioc lo hi, |y - x| < h ∧ bin h a y = bin h a x ∧ bin h' a' y ≠ bin h' a' x) ∧
    h * (nd ((1 / h' - 1 / h) * x - (a' / h' - a / h)) - 2 * |1 / h' - 1 / h| * h') ≤ hi - lo := by
  obtain ⟨p1, p2⟩ := (bin_eq_iff hh).1 (rfl : bin h a x = bin h a x)
  obtain ⟨p1', p2'⟩ := (bin_eq_iff hh').1 (rfl : bin h' a' x = bin h' a' x)
  set k := bin h a x
  set k' := bin h' a' x
  set l := x - (a + k * h) with hl
  set l' := x - (a' + k' * h') with hl'
  have l0 : 0 < l := by linarith
  have l1 : l ≤ h := by linarith
  have l0' : 0 < l' := by linarith
  have l1' : l' ≤ h' := by linarith
  set t := 1 / h' - 1 / h with ht
  have hhh : h * |t| * h' = |h - h'| := by
    have e : h - h' = h * (1 / h' - 1 / h) * h' := by field_simp
    rw [e, abs_mul, abs_mul, abs_of_pos hh, abs_of_pos hh']
  have key : h * nd (t * x - (a' / h' - a / h)) ≤ |l - l'| + |h - h'| := by
    have h1 := nd_le (t * x - (a' / h' - a / h)) (k' - k)
    have h2 : h * (t * x - (a' / h' - a / h) - ((k' - k : ℤ) : ℝ)) = (l' - l) + l' * ((h - h') / h') := by
      push_cast; rw [ht, hl, hl']; field_simp; ring
    have h3 : |l' * ((h - h') / h')| ≤ |h - h'| := by
      rw [abs_mul, abs_div, abs_of_pos l0', abs_of_pos hh', ← mul_div_assoc, div_le_iff₀ hh',
        mul_comm]
      gcongr
    calc _ ≤ h * |t * x - (a' / h' - a / h) - ((k' - k : ℤ) : ℝ)| := by gcongr
      _ = |(l' - l) + l' * ((h - h') / h')| := by rw [← h2, abs_mul, abs_of_pos hh]
      _ ≤ |l' - l| + |h - h'| := (abs_add_le _ _).trans (by gcongr)
      _ = _ := by rw [abs_sub_comm l' l]
  have key2 : h * (nd (t * x - (a' / h' - a / h)) - 2 * |t| * h') ≤ |l - l'| - |h - h'| := by
    linear_combination key - 2 * hhh
  rcases le_total l' l with hc | hc
  · refine ⟨x - l, x - l', fun y ⟨y1, y2⟩ => ⟨?_, ?_, fun he => ?_⟩, key2.trans ?_⟩
    · rw [abs_lt]; constructor <;> linarith
    · exact (bin_eq_iff hh).2 ⟨by linarith, by linarith⟩
    · have := ((bin_eq_iff hh').1 he).1
      linarith
    · rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg (h - h')]
  · refine ⟨x + (h' - l'), x + (h - l), fun y ⟨y1, y2⟩ => ⟨?_, ?_, fun he => ?_⟩, key2.trans ?_⟩
    · rw [abs_lt]; constructor <;> linarith
    · exact (bin_eq_iff hh).2 ⟨by linarith, by linarith⟩
    · have := ((bin_eq_iff hh').1 he).2
      linarith
    · rw [abs_of_nonpos (by linarith)]; linarith [neg_abs_le (h - h')]

end OracleCount.RegularSecond.LineGap
