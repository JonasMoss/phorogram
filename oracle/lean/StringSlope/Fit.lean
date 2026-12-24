module

public import StringSlope.Rule
import Mathlib.Tactic

/-! # The fitted slope of one window

`moment u v D` = (w/2) D(v) - ∫ D for w = v-u. Then the fitted slope is 12/w³ times the moment of
the empirical distribution function (`fit_eq`), and the same functional of the distribution function
is an average of f' (`trend_eq`). A bounded change of D changes the moment by a bounded amount. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString

variable {n : ℕ} {X : Fin n → ℝ} {f D : ℝ → ℝ} {u v x z g c s a : ℝ}

/-- The first moment of dD on [u,v] around the middle, if D(u) = 0. -/
def moment (u v : ℝ) (D : ℝ → ℝ) : ℝ := (v-u)/2 * D v - ∫ x in u..v, D x

theorem moment_le (huv : u ≤ v) (hD : ∀ x ∈ Icc u v, |D x| ≤ g) : |moment u v D| ≤ 3/2*(v-u)*g := by
  have h1 := hD v ⟨huv, le_rfl⟩
  have h2 : |∫ x in u..v, D x| ≤ g * (v-u) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (f := D) (C := g)
      fun x hx => hD x (Ioc_subset_Icc_self (uIoc_of_le huv ▸ hx))
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at this
  have h3 : |(v-u)/2 * D v| ≤ (v-u)/2*g := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (v-u)/2)]; gcongr
  have := abs_sub ((v-u)/2 * D v) (∫ x in u..v, D x)
  unfold moment; linarith

theorem moment_sub {D' : ℝ → ℝ} (h : IntervalIntegrable D volume u v)
    (h' : IntervalIntegrable D' volume u v) :
    moment u v (fun x => D x - D' x) = moment u v D - moment u v D' := by
  unfold moment; rw [intervalIntegral.integral_sub h h']; ring

theorem moment_linear (c : ℝ) : moment u v (fun x => c * (x-u)) = 0 := by
  unfold moment
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun x => x) u]
  simp; ring

/-! ### The sample -/

theorem moment_step (huv : u ≤ v) (a : ℝ) :
    (Icc u v).indicator (fun x => x - (u+v)/2) a =
      (v-u)/2 * ((if a ≤ v then (1:ℝ) else 0) - if a < u then 1 else 0) -
        ∫ x in u..v, ((if a ≤ x then (1:ℝ) else 0) - if a < u then 1 else 0) := by
  classical
  by_cases h1 : a < u
  · have e : ∫ x in u..v, ((if a ≤ x then (1:ℝ) else 0) - if a < u then 1 else 0) =
        ∫ x in u..v, (0:ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le huv] at hx
      simp [h1, (h1.trans_le hx.1).le]
    rw [e, indicator_of_notMem fun h : a ∈ Icc u v => absurd h.1 (not_le.mpr h1)]
    simp [h1, (h1.trans_le huv).le]
  · by_cases h2 : a ≤ v
    · have h1' := not_lt.mp h1
      have e : ∫ x in u..v, ((if a ≤ x then (1:ℝ) else 0) - if a < u then 1 else 0) = v - a := by
        have e1 : (fun x => (if a ≤ x then (1:ℝ) else 0) - if a < u then 1 else 0) =
            (Ici a).indicator fun _ => (1:ℝ) := by
          funext x; simp [indicator_apply, h1]
        have e2 : (Ici a ∩ Ioc u v : Set ℝ) =ᵐ[volume] Ioc a v := by
          have : (Ioi a ∩ Ioc u v : Set ℝ) = Ioc a v := by
            ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
            exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h1'.trans_lt h.1, h.2⟩⟩
          rw [← this]
          filter_upwards [Measure.ae_ne volume a] with x hx
          simp only [eq_iff_iff, mem_inter_iff, mem_Ici, mem_Ioi]
          exact and_congr_left fun _ => ⟨fun h => lt_of_le_of_ne h hx.symm, le_of_lt⟩
        rw [e1, intervalIntegral.integral_of_le huv, integral_indicator_const _ measurableSet_Ici,
          measureReal_restrict_apply measurableSet_Ici, measureReal_congr e2, smul_eq_mul, mul_one,
          Real.volume_real_Ioc_of_le h2]
      rw [e, indicator_of_mem (show a ∈ Icc u v from ⟨h1', h2⟩)]
      simp only [h1, h2, ite_true, ite_false]; ring
    · have e : ∫ x in u..v, ((if a ≤ x then (1:ℝ) else 0) - if a < u then 1 else 0) =
          ∫ x in u..v, (0:ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le huv] at hx
        have : ¬ a ≤ x := not_le.mpr (hx.2.trans_lt (not_le.mp h2))
        simp [h1, this]
      rw [e, indicator_of_notMem fun h : a ∈ Icc u v => h2 h.2]
      simp [h1, h2]

theorem upCdf_int (X : Fin n → ℝ) (u v : ℝ) : IntervalIntegrable (upCdf X) volume u v :=
  (upCdf_mono X).intervalIntegrable

theorem fit_eq (huv : u ≤ v) :
    fit X u v = 12/(v-u)^3 * moment u v fun x => upCdf X x - loCdf X u := by
  have hi (i : Fin n) : IntervalIntegrable
      (fun x => (if X i ≤ x then (1:ℝ) else 0) - if X i < u then 1 else 0) volume u v := by
    refine Monotone.intervalIntegrable fun x y hxy => ?_
    split_ifs <;> first | linarith | (exfalso; linarith)
  unfold fit moment
  congr 1
  simp only [moment_step huv]
  have e (x : ℝ) : upCdf X x - loCdf X u =
      (∑ i, ((if X i ≤ x then (1:ℝ) else 0) - if X i < u then 1 else 0))/n := by
    rw [upCdf, loCdf, Finset.sum_sub_distrib]; ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum fun i _ => hi i,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ### The density -/

/-- The slope of the line that is fitted to f in [u,v]. -/
def trend (f : ℝ → ℝ) (u v : ℝ) : ℝ := 12/(v-u)^3 * moment u v fun x => prim f x - prim f u

theorem prim_int (h : H1Density f) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    IntervalIntegrable (fun x => prim f x - prim f u) volume u v := by
  refine MonotoneOn.intervalIntegrable fun x hx y hy hxy => ?_
  rw [uIcc_of_le huv] at hx hy
  have := prim_diff h (hu.trans hx.1) hxy (hy.2.trans hv)
  have h2 : 0 ≤ ∫ s in x..y, f s := intervalIntegral.integral_nonneg hxy fun s hs =>
    h.nonneg s ⟨(hu.trans hx.1).trans hs.1, hs.2.trans (hy.2.trans hv)⟩
  linarith

theorem fit_noise (h : H1Density f) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hg : ∀ x ∈ Icc u v, gapErr f X u x ≤ g) : |fit X u v - trend f u v| ≤ 18*g/(v-u)^2 := by
  have hw : 0 < v-u := sub_pos.mpr huv
  have h1 := moment_le (g := g) (D := fun x => (upCdf X x - loCdf X u) - (prim f x - prim f u)) huv.le
    fun x hx => closed_le_gapErr.trans (hg x hx)
  rw [moment_sub ((upCdf_int X u v).sub intervalIntegrable_const) (prim_int h hu huv.le hv)] at h1
  rw [fit_eq huv.le, trend, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ 12/(v-u)^3 * (3/2*(v-u)*g) := by gcongr
    _ = _ := by field_simp; ring

/-- The weights of the average. -/
def kap (u v x : ℝ) : ℝ := 6/(v-u)^3 * ((x-u)*(v-x))

theorem kap_bound (huv : u < v) (hx : x ∈ Icc u v) : 0 ≤ kap u v x ∧ kap u v x ≤ 3/(2*(v-u)) := by
  have hw : 0 < v-u := sub_pos.mpr huv
  have h1 := sub_nonneg.mpr hx.1
  have h2 := sub_nonneg.mpr hx.2
  refine ⟨by unfold kap; positivity, ?_⟩
  have h3 : (x-u)*(v-x) ≤ (v-u)^2/4 := by nlinarith [sq_nonneg ((x-u)-(v-x))]
  calc kap u v x ≤ 6/(v-u)^3 * ((v-u)^2/4) := by unfold kap; gcongr
    _ = _ := by field_simp; ring

theorem kap_integral (huv : u < v) : ∫ x in u..v, kap u v x = 1 := by
  have hw : v-u ≠ 0 := (sub_pos.mpr huv).ne'
  have h1 (x : ℝ) : HasDerivAt (fun x => 6/(v-u)^3 * ((v-u)*(x-u)^2/2 - (x-u)^3/3)) (kap u v x) x := by
    have h2 := (hasDerivAt_id' x).sub_const u
    have h3 := (((h2.fun_pow 2).const_mul (v-u)).div_const 2).fun_sub ((h2.fun_pow 3).div_const 3)
    convert h3.const_mul (6/(v-u)^3) using 1
    unfold kap; push_cast; ring
  have hc : Continuous (kap u v) := by unfold kap; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x) (hc.intervalIntegrable _ _)]
  field_simp; ring

theorem trend_eq (h : H1Density f) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    trend f u v = ∫ x in u..v, kap u v x * deriv f x := by
  have hw : 0 < v-u := sub_pos.mpr huv
  have hD := h.dens
  -- in terms of f
  have e1 : ∫ x in u..v, kap u v x * deriv f x =
      ∫ x in u..v, 12/(v-u)^3 * ((x-(u+v)/2) * f x) := by
    have hk (x : ℝ) : HasDerivAt (kap u v) (6/(v-u)^3 * ((v-x) - (x-u))) x := by
      have h2 := (hasDerivAt_id' x).sub_const u
      have h3 := (hasDerivAt_id' x).const_sub v
      have h4 := (h2.fun_mul h3).const_mul (6/(v-u)^3)
      rwa [show 6/(v-u)^3 * (1*(v-x) + (x-u)*(-1)) = 6/(v-u)^3 * ((v-x) - (x-u)) by ring] at h4
    have hac : AbsolutelyContinuousOnInterval f u v := h.ac.mono (by
      rw [uIcc_of_le huv.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hu hv)
    have hkac : AbsolutelyContinuousOnInterval (kap u v) u v := by
      have hc1 : ContDiff ℝ 1 (kap u v) := by unfold kap; fun_prop
      exact hc1.contDiffOn.absolutelyContinuousOnInterval
    rw [hkac.integral_mul_deriv_eq_deriv_mul hac]
    have e2 : kap u v v = 0 := by simp [kap]
    have e3 : kap u v u = 0 := by simp [kap]
    rw [e2, e3, zero_mul, zero_mul, sub_zero, zero_sub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [(hk x).deriv]; ring
  rw [e1, trend, intervalIntegral.integral_const_mul]
  congr 1
  -- by parts
  have hsub {x : ℝ} (hx : x ∈ uIcc u v) : x ∈ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le huv.le] at hx; exact ⟨hu.trans hx.1, hx.2.trans hv⟩
  have e4 : ∫ x in u..v, (x-(u+v)/2) * f x = ∫ x in u..v, (x-(u+v)/2) * ext f x :=
    intervalIntegral.integral_congr fun x hx => by rw [ext_eq (hsub hx)]
  let P (x : ℝ) : ℝ := ∫ y in u..x, ext f y
  have hP (x : ℝ) : HasDerivAt P (ext f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hD.cont.intervalIntegrable _ _)
      (hD.cont.stronglyMeasurableAtFilter _ _) hD.cont.continuousAt
  have hPe {x : ℝ} (hx : x ∈ uIcc u v) : prim f x - prim f u = P x := by
    have hx' := hx
    rw [uIcc_of_le huv.le] at hx'
    rw [prim_diff h hu hx'.1 (hx'.2.trans hv)]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx'.1] at hy
    exact (ext_eq ⟨hu.trans hy.1, (hy.2.trans hx'.2).trans hv⟩).symm
  rw [e4, intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun _ => 1) (v := P)
    (fun x _ => (hasDerivAt_id' x).sub_const _) (fun x _ => hP x) intervalIntegrable_const
    (hD.cont.intervalIntegrable _ _)]
  have e5 : P u = 0 := intervalIntegral.integral_same
  rw [e5, moment, intervalIntegral.integral_congr fun x hx => hPe hx, hPe right_mem_uIcc]
  simp only [one_mul, mul_zero, sub_zero]; ring

/-- The fitted line is close to every constant that f' is close to. -/
theorem trend_sub (h : H1Density f) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (c : ℝ) :
    |trend f u v - c| ≤ 3/(2*(v-u)) * ∫ x in u..v, |deriv f x - c| := by
  have hc : Continuous (kap u v) := by unfold kap; fun_prop
  have hi : IntervalIntegrable (deriv f) volume u v :=
    h.ac.intervalIntegrable_deriv.mono_set (by
      rw [uIcc_of_le huv.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hu hv)
  have e : trend f u v - c = ∫ x in u..v, kap u v x * (deriv f x - c) := by
    have h1 : c = ∫ x in u..v, kap u v x * c := by
      rw [intervalIntegral.integral_mul_const, kap_integral huv, one_mul]
    conv_lhs => rw [trend_eq h hu huv hv, h1]
    have hc' : Continuous fun x => kap u v x * c := by fun_prop
    rw [← intervalIntegral.integral_sub (hi.continuousOn_mul hc.continuousOn)
      (hc'.intervalIntegrable _ _)]
    simp only [mul_sub]
  rw [e, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs huv.le).trans ?_
  have hi2 := (hi.sub (intervalIntegrable_const (c := c)))
  refine intervalIntegral.integral_mono_on huv.le (hi2.continuousOn_mul hc.continuousOn).abs
    (hi2.abs.const_mul _) fun x hx => ?_
  have h2 := kap_bound huv hx
  rw [abs_mul, abs_of_nonneg h2.1]
  gcongr
  exact h2.2

/-! ### The estimate -/

theorem signed_sub (hs : s = 1 ∨ s = -1) (hz : 0 ≤ z) (c : ℝ) :
    |signed X s z u v - c| ≤ |fit X u v - c| + z * se X u v + if s * c < 0 then |c| else 0 := by
  have hse : 0 ≤ z * se X u v := mul_nonneg hz (by unfold se; positivity)
  unfold signed
  set F := fit X u v
  set r := z * se X u v
  set y := s * F + r
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h0 : |y - s*c| ≤ |F - c| + r := by
    have e : y - s*c = s*(F-c) + r := by simp only [y]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hs1, one_mul, abs_of_nonneg hse]
  have e2 : s * max 0 y - c = s * (max 0 y - s*c) := by linear_combination c*hs2
  have e3 : |c| = |s*c| := by rw [abs_mul, hs1, one_mul]
  rw [e2, abs_mul, hs1, one_mul, e3]
  obtain ⟨h1, h2⟩ := abs_le.mp h0
  split_ifs with h3
  · rw [abs_of_neg h3, abs_le]
    rcases max_cases 0 y with h4 | h4 <;> constructor <;> linarith [abs_nonneg (F-c)]
  · push Not at h3
    rw [abs_le]
    rcases max_cases 0 y with h4 | h4 <;> constructor <;> linarith [abs_nonneg (F-c)]

theorem se_le {M : ℝ} (hM : 1 ≤ M) (hn : 3 ≤ n) {p : ℝ} (hp : 0 ≤ p)
    (hc : cnt X u v / n ≤ p + 40*M*errBound n p) : se X u v ≤ 23*M*errBound n p/(v-u)^2 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  have h1 : 1/(n:ℝ) ≤ Real.log n/n := by gcongr
  unfold se
  gcongr
  set ℓ := Real.log n/n
  have hℓ : 0 < ℓ := by positivity
  set E := errBound n p
  have h2 := Real.sq_sqrt (show 0 ≤ p*ℓ by positivity)
  have h3 := Real.sqrt_nonneg (p*ℓ)
  have hE : E = √(p*ℓ) + ℓ := rfl
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have h4 : p*ℓ ≤ E^2 := by rw [hE]; nlinarith
  have h5 : E*ℓ ≤ E^2 := by rw [hE]; nlinarith
  rw [Real.sqrt_le_left (by positivity)]
  have h0 : 0 ≤ p + 40*M*E := by positivity
  calc 12*(cnt X u v/n)/n ≤ 12*(p + 40*M*E)/n := by gcongr
    _ = 12*(p+40*M*E)*(1/n) := by ring
    _ ≤ 12*(p+40*M*E)*ℓ := by gcongr
    _ = 12*(p*ℓ) + 480*M*(E*ℓ) := by ring
    _ ≤ 12*E^2 + 480*M*E^2 := by gcongr
    _ ≤ (23*M*E)^2 := by
      have h6 : M ≤ M^2 := by nlinarith
      have h7 : 0 ≤ E^2 := sq_nonneg E
      nlinarith [mul_le_mul_of_nonneg_right h6 h7, mul_le_mul_of_nonneg_right (hM.trans h6) h7]

theorem errBound_mono {p q : ℝ} (hpq : p ≤ q) (n : ℕ) : errBound n p ≤ errBound n q := by
  have : 0 ≤ Real.log n / n := div_nonneg (Real.log_natCast_nonneg n) n.cast_nonneg
  unfold errBound; gcongr

/-- **The error of one window**, for all windows of a sample at once. -/
theorem window_error (h : H1Density f) {M : ℝ} (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M)
    (hn : 3 ≤ n) (hX : GridErr f n X) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hs : s = 1 ∨ s = -1) (hz : 0 ≤ z) (c : ℝ) :
    |signed X s z u v - c| ≤ 3/(2*(v-u)) * (∫ x in u..v, |deriv f x - c|) +
      720*M*(1+z) * (errBound n (∫ x in u..v, f x)/(v-u)^2) + if s * c < 0 then |c| else 0 := by
  set p := ∫ x in u..v, f x
  have hp0 : 0 ≤ p := intervalIntegral.integral_nonneg huv.le fun x hx =>
    h.nonneg x ⟨hu.trans hx.1, hx.2.trans hv⟩
  have hw : 0 < v-u := sub_pos.mpr huv
  have hE : 0 ≤ errBound n p := by
    have : 0 ≤ Real.log n / n := div_nonneg (Real.log_natCast_nonneg n) n.cast_nonneg
    unfold errBound; positivity
  have h1 (x) (hx : x ∈ Icc u v) : gapErr f X u x ≤ 40*M*errBound n p := by
    refine (hX.gapErr h hM hM1 hn hu hx.1 (hx.2.trans hv)).trans ?_
    gcongr
    refine errBound_mono ?_ n
    rw [← prim_diff h hu hx.1 (hx.2.trans hv), ← sub_nonneg,
      show p = prim f v - prim f u from (prim_diff h hu huv.le hv).symm, sub_sub_sub_cancel_right,
      prim_diff h (hu.trans hx.1) hx.2 hv]
    exact intervalIntegral.integral_nonneg hx.2 fun y hy =>
      h.nonneg y ⟨(hu.trans hx.1).trans hy.1, hy.2.trans hv⟩
  have h2 := fit_noise h hu huv hv h1
  have h3 := trend_sub h hu huv hv c
  have h4 := signed_sub (X := X) (u := u) (v := v) hs hz c
  have h5 : cnt X u v / n ≤ p + 40*M*errBound n p := by
    rw [cnt_eq (by omega) huv.le]
    have := (abs_le.mp (closed_le_gapErr.trans (h1 v ⟨huv.le, le_rfl⟩))).2
    rw [prim_diff h hu huv.le hv] at this; linarith
  have h6 := mul_le_mul_of_nonneg_left (se_le hM1 hn hp0 h5) hz
  have h7 := abs_sub_le (fit X u v) (trend f u v) c
  have h8 : 18*(40*M*errBound n p)/(v-u)^2 + z*(23*M*errBound n p/(v-u)^2) ≤
      720*M*(1+z) * (errBound n p/(v-u)^2) := by
    have : 0 ≤ z * (M * (errBound n p/(v-u)^2)) := by positivity
    have e : 18*(40*M*errBound n p)/(v-u)^2 + z*(23*M*errBound n p/(v-u)^2) =
      720*M*(errBound n p/(v-u)^2) + 23*(z*(M*(errBound n p/(v-u)^2))) := by ring
    rw [e]; linarith
  linarith

end OracleCount.StringSlope
