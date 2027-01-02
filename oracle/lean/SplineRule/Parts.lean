import SplineRule.Pilot
import SplineRule.Taylor

/-! # Only the derivative of order s matters

Lemma 1 of splines/learning.md, for separate pieces and for smooth splines of any order `s ≥ 1`. Integrate what
the fit leaves over, F_n - ĝ dx, `s` times. This gives `gap s X ĝ`.

* `gap_zeros`: it is zero at the cuts and, with its first `s - 1` derivatives, at 0 and 1.
  `gap_integral`, `gap_deriv`: `gap j` is the derivative of `gap (j+1)`.
* `loss_eq_crit`: the loss of the fit is ∫ ĝ² + 2(-1)^s ∫ gap · g^(s) plus a term without the space.
* `closest_iff_crit`: so a pilot acts on the choice of the cuts through its derivative of order `s` alone.
* `closest_add_poly`: a pilot may be wrong by any polynomial of degree below `s`.
* `IsSplineSpace.pieces`, `IsSplineSpace.smooth`: both families satisfy the hypothesis. -/

open MeasureTheory Set Polynomial Filter
open scoped Nat Topology Finset
noncomputable section
namespace SplineRule
variable {n m s j : ℕ} {X : Fin n → ℝ} {g h d : Fun} {V : Submodule ℝ Fun} {Z : Finset ℝ} {τ : ℝ}

/-! ## Definitions -/

/-- What the fit `h` leaves over, integrated `s` times: ∫ (x-y)^(s-1)/(s-1)! R(dy) over y < x, where
`R = F_n - h dx`. See `gap_eq`. -/
def gap (s : ℕ) (X : Fin n → ℝ) (h : Fun) (x : ℝ) : ℝ := rest X h fun y => ramp (s - 1) (x - y)

/-- The part of the loss that depends on the spline, for a target whose derivative of order `s` is `d`. -/
def crit (s : ℕ) (X : Fin n → ℝ) (d h : Fun) : ℝ := pair h h + 2 * (-1) ^ s * pair (gap s X h) d

/-- What Lemma 1 needs of a space: the polynomials of degree below `s` are in it, and for each cut `z` the
function (z-y)^(s-1) for y < z, and 0 for y ≥ z. -/
structure IsSplineSpace (s : ℕ) (Z : Finset ℝ) (V : Submodule ℝ Fun) : Prop where
  fitSpace : FitSpace V
  poly : ∀ p ∈ degreeLT ℝ s, (fun x => p.eval x) ∈ V
  ramp : ∀ z ∈ Z, (fun y => ramp (s - 1) (z - y)) ∈ V

/-! ## Both families are spline spaces -/

/-- **Separate pieces.** -/
theorem IsSplineSpace.pieces (hs : 1 ≤ s) (Z : Finset ℝ) : IsSplineSpace s Z (pieces s Z) where
  fitSpace := .pieces s Z
  poly p hp := ⟨fun _ => p, fun _ => hp, fun _ => rfl⟩
  ramp z hz := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
    refine ⟨fun k => if k < #{t ∈ Z | t ≤ z} then (m ! : ℝ)⁻¹ • (C z - Polynomial.X) ^ m else 0,
      fun k => ?_, fun y => ?_⟩
    · beta_reduce
      split_ifs
      · refine Submodule.smul_mem _ _ (mem_degreeLT.mpr ?_)
        refine (degree_pow_le _ _).trans_lt ?_
        rw [← neg_sub, degree_neg, degree_X_sub_C, nsmul_one]
        exact_mod_cast Nat.lt_succ_self m
      · exact zero_mem _
    · simp only [count_lt hz, SplineRule.ramp, sub_pos, Nat.add_sub_cancel]
      split_ifs
      · simp; ring
      · simp

theorem ramp_succ_deriv (m : ℕ) (t : ℝ) : HasDerivAt (ramp (m + 2)) (ramp (m + 1) t) t := by
  have hc (m : ℕ) : Continuous (ramp (m + 1)) := by
    have : ramp (m + 1) = fun t : ℝ => max t 0 ^ (m + 1) / ((m + 1)! : ℝ) := by
      funext t; rw [ramp]; split_ifs with h
      · rw [max_eq_left h.le]
      · rw [max_eq_right (not_lt.mp h)]; simp
    rw [this]; fun_prop
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (fun y hy => ?_) (hc _).continuousAt (hc _).continuousAt t
  rcases hy.lt_or_gt with hy | hy
  · have h1 : ramp (m + 2) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with t ht
      rw [ramp, ite_eq_right (not_lt.mpr (le_of_lt ht))]
    rw [ramp, ite_eq_right (not_lt.mpr hy.le)]
    exact (hasDerivAt_const y 0).congr_of_eventuallyEq h1
  · have h1 : ramp (m + 2) =ᶠ[𝓝 y] fun t => t ^ (m + 2) / (m + 2)! := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      rw [ramp, ite_eq_left (mem_Ioi.mp ht)]
    rw [ramp, ite_eq_left hy]
    refine (((hasDerivAt_pow (m + 2) y).div_const _).congr_of_eventuallyEq h1).congr_deriv ?_
    rw [Nat.factorial_succ (m + 1)]
    push_cast
    field_simp
    ring

theorem ramp_contDiff (k m : ℕ) : ContDiff ℝ k (ramp (m + k + 1)) := by
  induction k with
  | zero =>
    have : ramp (m + 0 + 1) = fun t : ℝ => max t 0 ^ (m + 1) / ((m + 1)! : ℝ) := by
      funext t; rw [ramp]; split_ifs with h
      · rw [max_eq_left h.le]
      · rw [max_eq_right (not_lt.mp h)]; simp
    rw [this]
    exact contDiff_zero.mpr (by fun_prop)
  | succ k ih =>
    have h1 : deriv (ramp (m + (k + 1) + 1)) = ramp (m + k + 1) :=
      funext fun t => (ramp_succ_deriv (m + k) t).deriv
    push_cast
    refine contDiff_succ_iff_deriv.mpr ⟨fun t => (ramp_succ_deriv (m + k) t).differentiableAt, ?_, ?_⟩
    · intro h; exact absurd h (by simp)
    · rw [h1]; exact ih

/-- **Smooth splines.** -/
theorem IsSplineSpace.smooth (hs : 1 ≤ s) (Z : Finset ℝ) : IsSplineSpace s Z (smooth s Z) where
  fitSpace := .smooth s Z
  poly p hp := ⟨(IsSplineSpace.pieces hs Z).poly p hp, fun k _ => p.contDiff_aeval (𝕜 := ℝ) k⟩
  ramp z hz := ⟨(IsSplineSpace.pieces hs Z).ramp z hz, fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have := ramp_contDiff k m
    rw [show m + (k + 2) - 1 = m + k + 1 by omega]
    exact this.comp (contDiff_const.sub contDiff_id)⟩

theorem separate_isSplineSpace (hs : 1 ≤ s) : ∀ V ∈ separateSpaces s, ∃ Z, IsSplineSpace s Z V := by
  rintro _ ⟨Z, -, rfl⟩; exact ⟨Z, .pieces hs Z⟩

theorem smooth_isSplineSpace (hs : 1 ≤ s) : ∀ V ∈ smoothSpaces s, ∃ Z, IsSplineSpace s Z V := by
  rintro _ ⟨Z, -, rfl⟩; exact ⟨Z, .smooth hs Z⟩

/-! ## The function G -/

theorem rest_congr {u v : Fun} (h1 : ∀ i, u (X i) = v (X i)) (h2 : ∀ x ∈ Ioo (0:ℝ) 1, u x = v x) :
    rest X h u = rest X h v := by
  rw [rest, rest, mean, mean, Finset.sum_congr rfl fun i _ => h1 i, pair, pair,
    intervalIntegral.integral_congr_Ioo_of_le (g := fun x => h x * v x) zero_le_one fun x hx => by
      rw [h2 x hx]]

/-- The fit leaves nothing over in its space. -/
theorem rest_zero (hh : IsFit V X h) {v : Fun} (hv : v ∈ V) : rest X h v = 0 := by
  rw [rest, hh.eq v hv, sub_self]

theorem ramp_left (m : ℕ) {u : Fun} (hu : Square u) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ y in (0:ℝ)..1, ramp m (x - y) * u y = ∫ y in (0:ℝ)..x, (x - y) ^ m / m ! * u y := by
  have hi := (ramp_square m hx.2).mul hu
  have h0 : uIcc 0 x ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hx.2
  have h1 : uIcc x 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.1 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set h0) (hi.mono_set h1),
    intervalIntegral.integral_congr_Ioo_of_le (a := x) (g := fun _ => 0) hx.2 fun y hy => by
      rw [ramp, ite_eq_right (by linarith [hy.1]), zero_mul],
    intervalIntegral.integral_zero, add_zero]
  exact intervalIntegral.integral_congr_Ioo_of_le hx.1 fun y hy => by
    rw [ramp, ite_eq_left (by linarith [hy.2])]

theorem ramp_right (m : ℕ) {u : Fun} (hu : Square u) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    ∫ t in (0:ℝ)..1, ramp m (t - y) * u t = ∫ t in y..1, (t - y) ^ m / m ! * u t := by
  have hi := (ramp_square' m hy.1).mul hu
  have h0 : uIcc 0 y ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hy.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hy.2
  have h1 : uIcc y 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hy.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hy.1 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set h0) (hi.mono_set h1),
    intervalIntegral.integral_congr_Ioo_of_le (a := 0) (g := fun _ => 0) hy.1 fun t ht => by
      rw [ramp, ite_eq_right (by linarith [ht.2]), zero_mul],
    intervalIntegral.integral_zero, zero_add]
  exact intervalIntegral.integral_congr_Ioo_of_le hy.2 fun t ht => by
    rw [ramp, ite_eq_left (by linarith [ht.1])]

/-- `gap` written out. -/
theorem gap_eq (X : Fin n → ℝ) (hh : Square h) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    gap s X h x = (∑ i, if X i < x then (x - X i) ^ (s - 1) / (s - 1)! else 0) / n -
      ∫ y in (0:ℝ)..x, (x - y) ^ (s - 1) / (s - 1)! * h y := by
  rw [gap, rest, pair_comm, pair, ramp_left _ hh hx]
  simp only [mean, ramp, sub_pos]

/-- The first integral: the empirical distribution function less the integral of the fit. -/
theorem gap_one (X : Fin n → ℝ) (hh : Square h) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    gap 1 X h x = (∑ i, if X i < x then 1 else 0) / n - ∫ y in (0:ℝ)..x, h y := by
  simp [gap_eq X hh hx]

/-- `gap j` is the derivative of `gap (j + 1)`, in the integrated form. -/
theorem gap_integral (hj : 1 ≤ j) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (hh : Square h) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : gap (j + 1) X h x = ∫ t in (0:ℝ)..x, gap j X h t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  let d : Fun := (Iio x).indicator fun _ => 1
  have hd : Square d := MemLp.indicator measurableSet_Iio.nullMeasurableSet (memLp_const 1)
  have key (u : Fun) : ∫ t in (0:ℝ)..1, u t * d t = ∫ t in (0:ℝ)..x, u t := by
    have e : (fun t => u t * d t) = (Iio x).indicator u := by
      funext t; by_cases ht : t < x <;> simp [d, indicator, ht]
    rw [e, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hx.1,
      setIntegral_indicator measurableSet_Iio, integral_Ioc_eq_integral_Ioo]
    congr 2
    ext t
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hx.2⟩, h.2⟩⟩
  rw [← key]
  refine Eq.trans ?_ (integral_rest (m := m) hX hh hd).symm
  have h1 {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
      ∫ t in (0:ℝ)..1, ramp m (t - y) * d t = ramp (m + 1) (x - y) := by
    rw [key]
    rcases lt_or_ge y x with hyx | hyx
    · have hi := (ramp_square' m hy.1).int
      have h0 : uIcc 0 y ⊆ uIcc 0 1 := by
        rw [uIcc_of_le hy.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hy.2
      have h1 : uIcc y x ⊆ uIcc 0 1 := by
        rw [uIcc_of_le hyx.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hy.1 hx.2
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set h0) (hi.mono_set h1),
        intervalIntegral.integral_congr_Ioo_of_le (a := 0) (g := fun _ => 0) hy.1 fun t ht => by
          rw [ramp, ite_eq_right (by linarith [ht.2])],
        intervalIntegral.integral_congr_Ioo_of_le (a := y) (g := fun t => (t - y) ^ m / m !) hyx.le
          fun t ht => by rw [ramp, ite_eq_left (by linarith [ht.1])],
        intervalIntegral.integral_zero, zero_add, ramp, ite_eq_left (by linarith),
        intervalIntegral.integral_comp_sub_right (fun t => t ^ m / m !), sub_self,
        intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
      push_cast
      field_simp
      simp
    · rw [ramp, ite_eq_right (by linarith)]
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) hx.1 fun t ht => by
        rw [ramp, ite_eq_right (by linarith [ht.2])]]
      simp
  exact (rest_congr (fun i => h1 (hX i)) fun y hy => h1 ⟨hy.1.le, hy.2.le⟩).symm

theorem gap_intervalIntegrable (hj : 1 ≤ j) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (hh : Square h) :
    IntervalIntegrable (gap j X h) volume 0 1 := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h1 : ContinuousOn (fun x => ∫ y in (0:ℝ)..x, h y) (uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval' hh.int left_mem_uIcc
    have h2 (i : Fin n) : IntervalIntegrable (fun x => if X i < x then (1:ℝ) else 0) volume 0 1 := by
      have : Square fun x => if X i < x then (1:ℝ) else 0 := MemLp.of_bound
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const).aestronglyMeasurable 1
        (.of_forall fun x => by split_ifs <;> simp)
      exact this.int
    have h3 := ((IntervalIntegrable.sum Finset.univ fun i _ => h2 i).div_const (n:ℝ)).sub
      h1.intervalIntegrable
    refine h3.congr fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    simp [gap_one X hh ⟨hx.1.le, hx.2⟩]
  | succ j hj ih =>
    have h1 : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, gap j X h t) (uIcc 0 1) :=
      intervalIntegral.continuousOn_primitive_interval' ih left_mem_uIcc
    refine h1.intervalIntegrable.congr fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    exact (gap_integral hj hX hh ⟨hx.1.le, hx.2⟩).symm

theorem gap_continuousOn (hj : 2 ≤ j) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (hh : Square h) :
    ContinuousOn (gap j X h) (Icc 0 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  have h1 : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, gap j X h t) (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval' (gap_intervalIntegrable (by omega) hX hh) left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at h1
  exact h1.congr fun x hx => gap_integral (by omega) hX hh hx

/-- `gap j` is the derivative of `gap (j + 1)` on [0,1], for `j ≥ 2`. For `j = 1` there is a corner at each
observation, and only `gap_integral` holds. -/
theorem gap_deriv (hj : 2 ≤ j) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (hh : Square h) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : HasDerivWithinAt (gap (j + 1) X h) (gap j X h x) (Icc 0 1) x := by
  let c := IccExtend (zero_le_one' ℝ) ((Icc (0:ℝ) 1).domRestrict (gap j X h))
  have hc : Continuous c := (gap_continuousOn hj hX hh).domRestrict.Icc_extend'
  have e {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : c t = gap j X h t := IccExtend_of_mem _ _ ht
  rw [← e hx]
  refine (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) hx
  rw [gap_integral (by omega) hX hh ht]
  refine intervalIntegral.integral_congr fun y hy => (e ?_).symm
  rw [uIcc_of_le ht.1] at hy
  exact ⟨hy.1, hy.2.trans ht.2⟩

/-- **The zeros.** For separate pieces and smooth splines, `gap s` is zero at the cuts. It is zero at 0 and 1,
and so are its derivatives `gap j`, 1 ≤ j < s. -/
theorem gap_zeros (hV : IsSplineSpace s Z V) (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hh : IsFit V X h) :
    (∀ z ∈ Z, gap s X h z = 0) ∧ ∀ j, 1 ≤ j → j ≤ s → gap j X h 0 = 0 ∧ gap j X h 1 = 0 := by
  refine ⟨fun z hz => rest_zero hh (hV.ramp z hz), fun j hj hjs => ⟨?_, ?_⟩⟩
  · rw [gap, rest_congr (v := 0) (fun i => ?_) fun y hy => ?_]
    · simp [rest, mean, pair]
    · rw [ramp, ite_eq_right (by linarith [(hX i).1])]; rfl
    · rw [ramp, ite_eq_right (by linarith [hy.1])]; rfl
  · let p : ℝ[X] := ((j - 1)! : ℝ)⁻¹ • (C 1 - Polynomial.X) ^ (j - 1)
    have hp : p ∈ degreeLT ℝ s := by
      refine Submodule.smul_mem _ _ (mem_degreeLT.mpr ?_)
      refine (degree_pow_le _ _).trans_lt ?_
      rw [← neg_sub, degree_neg, degree_X_sub_C, nsmul_one]
      exact_mod_cast (show j - 1 < s by omega)
    have h1 {y : ℝ} (hy : y < 1) : ramp (j - 1) (1 - y) = p.eval y := by
      rw [ramp, ite_eq_left (by linarith)]; simp [p]; ring
    rw [gap, rest_congr (v := fun y => p.eval y) (fun i => h1 (hX i).2) fun y hy => h1 hy.2]
    exact rest_zero hh (hV.poly p hp)

/-! ## The identity -/

/-- By parts, `s` times: ∫ g dR = (-1)^s ∫ gap · g^(s). Only the polynomials in `V` are used. -/
theorem rest_eq (hs : 1 ≤ s) (hV : IsSplineSpace s Z V) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1) (hh : IsFit V X h)
    (hg : Hs s g) : rest X h g = (-1) ^ s * pair (gap s X h) (iteratedDeriv s g) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have hhs := hV.fitSpace.square h hh.mem
  obtain ⟨p, hp, hT⟩ := exists_taylor hg (right_mem_Icc.mpr (zero_le_one' ℝ))
  have hps : Square fun x => p.eval x := p.continuous.continuousOn.square
  have h1 : pair (gap (m + 1) X h) (iteratedDeriv (m + 1) g) =
      rest X h ((-1 : ℝ) ^ (m + 1) • (g - fun x => p.eval x)) := by
    refine (integral_rest (m := m) hX hhs hg.square).trans ?_
    have h2 {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
        ∫ t in (0:ℝ)..1, ramp m (t - y) * iteratedDeriv (m + 1) g t =
          ((-1 : ℝ) ^ (m + 1) • (g - fun x => p.eval x)) y := by
      rw [ramp_right m hg.square hy]
      simp only [Pi.smul_apply, Pi.sub_apply, hT y hy, smul_eq_mul, add_sub_cancel_left, ← mul_assoc,
        ← mul_pow]
      norm_num
    exact rest_congr (fun i => h2 (hX i)) fun y hy => h2 ⟨hy.1.le, hy.2.le⟩
  have h3 : rest X h ((-1 : ℝ) ^ (m + 1) • (g - fun x => p.eval x)) = (-1) ^ (m + 1) * rest X h g := by
    have h4 := rest_zero hh (hV.poly p hp)
    rw [rest] at h4 ⊢
    have h5 : mean X (g - fun x => p.eval x) = mean X g - mean X fun x => p.eval x := by
      simp [mean, Finset.sum_sub_distrib, sub_div]
    rw [mean_smul, pair_comm, pair_smul_left, pair_sub_left hg.continuousOn.square hps hhs, pair_comm _ h,
      pair_comm _ h, h5, rest]
    linear_combination -(-1) ^ (m + 1) * h4
  rw [h1, h3, ← mul_assoc, ← mul_pow]
  norm_num

/-- **Lemma 1.** For a fit in a spline space of order `s` and `g` in H^s, the squared distance from the fit to
`g` is `crit`, which sees `g` through its derivative of order `s` alone, plus a term without the space. -/
theorem loss_eq_crit (hs : 1 ≤ s) (hV : IsSplineSpace s Z V) (hX : ∀ i, X i ∈ Icc (0:ℝ) 1)
    (hh : IsFit V X h) (hg : Hs s g) :
    loss g h = crit s X (iteratedDeriv s g) h + (pair g g - 2 * mean X g) := by
  have h1 := rest_eq hs hV hX hh hg
  rw [rest] at h1
  rw [loss_expand hg.continuousOn.square (hV.fitSpace.square h hh.mem), crit]
  linear_combination 2 * h1

/-! ## What the pilot must know -/

/-- A pilot in H^s acts on the choice of the cuts through its derivative of order `s` alone. -/
theorem closest_iff_crit {𝒱 : Set (Submodule ℝ Fun)} (hs : 1 ≤ s) (h𝒱 : ∀ V ∈ 𝒱, ∃ Z, IsSplineSpace s Z V)
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hg : Hs s g) :
    Closest 𝒱 g X V τ ↔ V ∈ 𝒱 ∧ ∀ V' ∈ 𝒱,
      crit s X (iteratedDeriv s g) (fit V X) ≤ crit s X (iteratedDeriv s g) (fit V' X) + τ := by
  have key {V} (hV : V ∈ 𝒱) : loss g (fit V X) =
      crit s X (iteratedDeriv s g) (fit V X) + (pair g g - 2 * mean X g) := by
    obtain ⟨Z, hZ⟩ := h𝒱 V hV
    exact loss_eq_crit hs hZ (fun i => Ico_subset_Icc_self (hX i)) (isFit_fit hZ.fitSpace hX) hg
  refine and_congr_right fun hV => forall₂_congr fun V' hV' => ?_
  rw [key hV, key hV']
  constructor <;> intro h <;> linarith

/-- The pilot may be wrong by any polynomial of degree below `s`. Here `g` is any square integrable pilot. -/
theorem closest_add_poly {𝒱 : Set (Submodule ℝ Fun)} (h𝒱 : ∀ V ∈ 𝒱, ∃ Z, IsSplineSpace s Z V)
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (hg : Square g) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ s) :
    Closest 𝒱 (g + fun x => p.eval x) X V τ ↔ Closest 𝒱 g X V τ := by
  have hps : Square fun x => p.eval x := p.continuous.continuousOn.square
  have key {V} (hV : V ∈ 𝒱) : loss (g + fun x => p.eval x) (fit V X) = loss g (fit V X) +
      (pair (g + fun x => p.eval x) (g + fun x => p.eval x) - pair g g - 2 * mean X fun x => p.eval x) := by
    obtain ⟨Z, hZ⟩ := h𝒱 V hV
    have h1 := isFit_fit hZ.fitSpace hX
    have h2 := hZ.fitSpace.square _ h1.mem
    rw [loss_expand (hg.add hps) h2, loss_expand hg h2, pair_comm _ (g + _), pair_add_left hg hps h2,
      pair_comm g (fit V X), pair_comm (fun x => p.eval x) (fit V X), h1.eq _ (hZ.poly p hp)]
    ring
  refine and_congr_right fun hV => forall₂_congr fun V' hV' => ?_
  rw [key hV, key hV']
  constructor <;> intro h <;> linarith

end SplineRule
