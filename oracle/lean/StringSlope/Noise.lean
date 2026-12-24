module

public import StringSlope.Shape
import Mathlib.Tactic

/-! # The noise and the sign

G is a function with ∫ |f'| ≤ G(x)|I| for all intervals I that contain x. `noise_run`: the noise of a
window with a long run is at most (128 log n/K)^{1/2} G(x). `ends_slope`: in a short stretch the
means of f over the two extreme pieces differ by more than ε/|H|. This bounds the noise of short
stretches (`noise_short`) and shows that their sign is right (`sign_short`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString

variable {n m a b i j K : ℕ} {X : Fin n → ℝ} {f S : ℝ → ℝ} {t w : ℕ → ℝ}
  {ε g u v x y z c p q M A lam s : ℝ}

theorem deriv_int (h : H1Density f) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    IntervalIntegrable (deriv f) volume u v :=
  h.ac.intervalIntegrable_deriv.mono_set (by
    rw [uIcc_of_le huv, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hu hv)

theorem f_int (h : H1Density f) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    IntervalIntegrable f volume u v :=
  ((h1_contOn h).mono (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).intervalIntegrable

theorem move (h : H1Density f) (hu : 0 ≤ u) (hv : v ≤ 1) (hy : y ∈ Icc u v) (hz : z ∈ Icc u v)
    (c : ℝ) : |(f y - c*y) - (f z - c*z)| ≤ ∫ x in u..v, |deriv f x - c| := by
  wlog hyz : z ≤ y generalizing y z
  · rw [abs_sub_comm]; exact this hz hy (le_of_not_ge hyz)
  have huv : u ≤ v := hy.1.trans hy.2
  have hi := deriv_int h (hu.trans hz.1) hyz (hy.2.trans hv)
  have hac : AbsolutelyContinuousOnInterval f z y := h.ac.mono (by
    rw [uIcc_of_le hyz, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (hu.trans hz.1) (hy.2.trans hv))
  have e : (f y - c*y) - (f z - c*z) = ∫ x in z..y, (deriv f x - c) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, hac.integral_deriv_eq_sub,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [e]
  refine (intervalIntegral.abs_integral_le_integral_abs hyz).trans ?_
  exact intervalIntegral.integral_mono_interval hz.1 hyz hy.2 (ae_of_all _ fun _ => abs_nonneg _)
    ((deriv_int h hu huv hv).sub intervalIntegrable_const).abs

/-- The mean of f over a part of [u,v]. -/
theorem mean_move (h : H1Density f) (hu : 0 ≤ u) (hv : v ≤ 1) (h1 : u ≤ p) (h2 : p < q) (h3 : q ≤ v)
    (hz : z ∈ Icc u v) (c : ℝ) :
    |(∫ x in p..q, f x)/(q-p) - c*((p+q)/2) - (f z - c*z)| ≤ ∫ x in u..v, |deriv f x - c| := by
  have hw : 0 < q-p := sub_pos.mpr h2
  have hfi := f_int h (hu.trans h1) h2.le (h3.trans hv)
  have hl : IntervalIntegrable (fun x : ℝ => c*x) volume p q :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have e : (∫ x in p..q, f x)/(q-p) - c*((p+q)/2) - (f z - c*z) =
      (∫ x in p..q, ((f x - c*x) - (f z - c*z)))/(q-p) := by
    rw [intervalIntegral.integral_sub (hfi.sub hl) intervalIntegrable_const,
      intervalIntegral.integral_sub hfi hl, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp; ring
  rw [e, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q)
    (f := fun x => (f x - c*x) - (f z - c*z)) (C := ∫ x in u..v, |deriv f x - c|) fun x hx => by
      rw [uIoc_of_le h2.le] at hx
      exact move h hu hv ⟨h1.trans hx.1.le, hx.2.trans h3⟩ hz c
  rwa [Real.norm_eq_abs, abs_of_pos hw] at this

/-- **A window with a long run.** -/
theorem noise_run (h : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M)
    (hn : 3 ≤ n) (hnM : 2*M ≤ n) (hX : GridErr f n X) (hR : NoRun f K n X)
    (hK : 81*M*Real.log n < K) (hs : s = 1 ∨ s = -1) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hrun : ∀ u' v', u' ≤ u → v ≤ v' → RunIn s K u' v' X) (hcnt : (K:ℝ) ≤ cnt X u v)
    (hA : ∀ u' v', 0 ≤ u' → u' ≤ u → v ≤ v' → v' ≤ 1 → ∫ y in u'..v', |deriv f y| ≤ A * (v'-u')) :
    (errBound n (∫ x in u..v, f x) / (v-u)^2)^2 ≤ 128 * (Real.log n / K) * A^2 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  have hK0 : (0:ℝ) < K := lt_of_le_of_lt (by positivity) hK
  set P := ∫ x in u..v, f x
  have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg huv.le fun x hx =>
    h.nonneg x ⟨hu.trans hx.1, hx.2.trans hv⟩
  have hw : 0 < v-u := sub_pos.mpr huv
  set ℓ := Real.log n / n
  have hℓ : 0 < ℓ := by positivity
  have hℓn : 1/n ≤ ℓ := by simp only [ℓ]; gcongr
  -- the mass is large
  have hP : ℓ ≤ P := by
    by_contra! hlt
    have h1 : cnt X u v / n ≤ P + 40*M*errBound n P := by
      rw [cnt_eq (by omega) huv.le]
      have := (abs_le.mp (closed_le_gapErr.trans (hX.gapErr h hM hM1 hn hu huv.le hv))).2
      rw [prim_diff h hu huv.le hv] at this; linarith
    have h2 : errBound n P ≤ 2*ℓ := by
      have : √(P*ℓ) ≤ ℓ := by
        rw [Real.sqrt_le_left hℓ.le]; nlinarith
      change √(P*ℓ) + ℓ ≤ _; linarith
    have h3 : (K:ℝ)/n ≤ 81*M*ℓ := by
      calc (K:ℝ)/n ≤ cnt X u v / n := by gcongr
        _ ≤ P + 40*M*errBound n P := h1
        _ ≤ ℓ + 40*M*(2*ℓ) := by gcongr
        _ ≤ 81*M*ℓ := by nlinarith
    rw [div_le_iff₀ hn0] at h3
    have : 81*M*ℓ*n = 81*M*Real.log n := by simp only [ℓ]; field_simp
    linarith
  -- the outer interval
  obtain ⟨N, hN'⟩ : ∃ N : ℝ, N = ((n^2:ℕ):ℝ) := ⟨_, rfl⟩
  have hNe : N = (n:ℝ)^2 := by rw [hN']; push_cast; rfl
  have hN : 0 < N := by rw [hNe]; positivity
  set i := ⌊u*N⌋₊
  set j := ⌈v*N⌉₊
  have hi1 : (i:ℝ) ≤ u*N := Nat.floor_le (by positivity)
  have hi2 : u*N < i+1 := Nat.lt_floor_add_one _
  have hj1 : v*N ≤ j := Nat.le_ceil _
  have hj2 : (j:ℝ) < v*N+1 := Nat.ceil_lt_add_one (mul_nonneg (hu.trans huv.le) hN.le)
  have hij : i < j := by
    have : (i:ℝ) < j := hi1.trans_lt ((mul_lt_mul_of_pos_right huv hN).trans_le hj1)
    exact_mod_cast this
  have hjN : j ≤ n^2 := Nat.ceil_le.mpr (by rw [← hN']; nlinarith)
  obtain ⟨u', hu'⟩ : ∃ u', u' = (i:ℝ)/N := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = (j:ℝ)/N := ⟨_, rfl⟩
  have q1 : u' ≤ u := by rwa [hu', div_le_iff₀ hN]
  have q2 : u ≤ u' + 1/N := by rw [hu', ← add_div, le_div_iff₀ hN]; exact hi2.le
  have q3 : v ≤ v' := by rwa [hv', le_div_iff₀ hN]
  have q4 : v' ≤ v + 1/N := by
    rw [hv', div_le_iff₀ hN, add_mul, one_div_mul_cancel hN.ne']; exact hj2.le
  have q5 : v' ≤ 1 := by rw [hv', div_le_one hN, hN']; exact_mod_cast hjN
  have q6 : 0 ≤ u' := by rw [hu']; positivity
  have hw' : 0 < v'-u' := by linarith
  -- the window is not short
  have hPM : P ≤ M*(v-u) := by
    refine (intervalIntegral.integral_mono_on huv.le (f_int h hu huv.le hv)
      intervalIntegrable_const (g := fun _ => M)
      fun x hx => hM x ⟨hu.trans hx.1, hx.2.trans hv⟩).trans_eq ?_
    simp; ring
  have q7 : v'-u' ≤ 2*(v-u) := by
    have h1 : 1/(n:ℝ) ≤ M*(v-u) := hℓn.trans (hP.trans hPM)
    have h2 : 2/N ≤ v-u := by
      rw [hNe, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hn0] at h1
      nlinarith
    have : 2/N = 1/N + 1/N := by ring
    linarith
  -- the slope that the run needs
  set P' := ∫ x in u'..v', f x
  have hPP : P ≤ P' := intervalIntegral.integral_mono_interval q1 huv.le q3
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx =>
      h.nonneg x ⟨q6.trans hx.1.le, hx.2.trans q5⟩)) (f_int h q6 (sub_nonneg.mp hw'.le) q5)
  set r := P'/(v'-u')
  have hr : 0 < r := div_pos (hℓ.trans_le (hP.trans hPP)) hw'
  have h1 := hR i j hij hjN s hs (by rw [← hN', ← hu', ← hv']; exact hrun u' v' q1 q3) r hr
    (by rw [← hN', ← hu', ← hv']; simp only [r, P']; field_simp)
  rw [← hN', ← hu', ← hv'] at h1
  have hQ := hA u' v' q6 q1 q3 q5
  have hQ0 : 0 ≤ ∫ y in u'..v', |deriv f y| :=
    intervalIntegral.integral_nonneg (sub_nonneg.mp hw'.le) fun _ _ => abs_nonneg _
  have h2 : ∫ x in u'..v', (f x - r)^2 ≤ A^2 * (v'-u')^3 := by
    have h3 : ∫ x in u'..v', (f x - r)^2 ≤ ∫ x in u'..v', (A*(v'-u'))^2 := by
      have hc : ContinuousOn (fun x => (f x - r)^2) (uIcc u' v') := by
        rw [uIcc_of_le (sub_nonneg.mp hw'.le)]
        exact (((h1_contOn h).mono (Icc_subset_Icc q6 q5)).sub continuousOn_const).pow 2
      refine intervalIntegral.integral_mono_on (sub_nonneg.mp hw'.le) hc.intervalIntegrable
        intervalIntegrable_const fun x hx => ?_
      have h4 := mean_move h q6 q5 le_rfl (sub_pos.mp hw') le_rfl hx 0
      simp only [zero_mul, sub_zero] at h4
      rw [abs_sub_comm] at h4
      exact sq_le_sq' (by linarith [(abs_le.mp h4).1]) ((abs_le.mp h4).2.trans hQ)
    refine h3.trans_eq ?_
    simp; ring
  -- the end
  have h3 : r * K ≤ 2*n*A^2*(v'-u')^3 := by nlinarith [mul_le_mul_of_nonneg_left h2 hn0.le]
  have h4 : errBound n P ≤ 2*√(P*ℓ) := by
    have : ℓ ≤ √(P*ℓ) := Real.le_sqrt_of_sq_le (by nlinarith)
    change √(P*ℓ) + ℓ ≤ _; linarith
  have h5 : errBound n P ^2 ≤ 4*(P*ℓ) := by
    have h0 : 0 ≤ errBound n P := add_nonneg (Real.sqrt_nonneg _) hℓ.le
    have := pow_le_pow_left₀ h0 h4 2
    rwa [mul_pow, Real.sq_sqrt (by positivity), show (2:ℝ)^2 = 4 by norm_num] at this
  have h6 : P ≤ r*(v'-u') := by simp only [r]; rwa [div_mul_cancel₀ _ hw'.ne']
  have h7 : (v'-u')^4 ≤ 16*(v-u)^4 := by
    calc (v'-u')^4 ≤ (2*(v-u))^4 := by gcongr
      _ = _ := by ring
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h8 : (n:ℝ)*ℓ = Real.log n := by simp only [ℓ]; field_simp
  have h9 : P*K ≤ 2*n*A^2*(v'-u')^4 := by
    calc P*K ≤ r*(v'-u')*K := by gcongr
      _ = (r*K)*(v'-u') := by ring
      _ ≤ (2*n*A^2*(v'-u')^3)*(v'-u') := by gcongr
      _ = _ := by ring
  have h10 : P*K ≤ 2*n*A^2*(16*(v-u)^4) := h9.trans (by gcongr)
  calc errBound n P^2 ≤ 4*(P*ℓ) := h5
    _ = 4*ℓ/K*(P*K) := by field_simp
    _ ≤ 4*ℓ/K*(2*n*A^2*(16*(v-u)^4)) := mul_le_mul_of_nonneg_left h10 (by positivity)
    _ = 128*((n*ℓ)/K)*A^2*((v-u)^2)^2 := by ring
    _ = _ := by rw [h8]

/-! ### Short stretches -/

section
variable (T : Taut (upCdf X) (loCdf X) S ε m t w) (H : Stretch m w a b) (h : H1Density f)
  (hε : 0 < ε) (h1 : gapErr f X (t a) (t (a+1)) ≤ ε/2) (h2 : gapErr f X (t b) (t (b+1)) ≤ ε/2)
include T H h hε h1 h2

theorem ends_slope : ε/(t (b+1) - t a) ≤
    dir w a * ((∫ x in t b..t (b+1), f x)/(t (b+1) - t b) -
      (∫ x in t a..t (a+1), f x)/(t (a+1) - t a)) := by
  have hm := H.lt_m
  have hab := H.lt
  obtain ⟨h3, h4⟩ := stretch_ends T H hε.le h1 h2
  have la := sub_pos.mpr (T.lt a (by omega))
  have lb := sub_pos.mpr (T.lt b hm)
  have hd := dir_mono T H (i := a) (j := b) le_rfl hab le_rfl
  rw [prim_diff h (knot_mem T (by omega)).1 (T.lt a (by omega)).le (knot_mem T (by omega)).2] at h3
  rw [prim_diff h (knot_mem T (by omega)).1 (T.lt b (by omega)).le (knot_mem T hm).2] at h4
  have ha : t a ≤ t b := T.mono hab.le
  have ha' : t (a+1) ≤ t (b+1) := T.mono (by omega)
  have hL : 0 < t (b+1) - t a := by linarith
  have h5 : dir w a * ((∫ x in t a..t (a+1), f x)/(t (a+1) - t a)) ≤
      dir w a * w a - (ε/2)/(t (b+1) - t a) := by
    have : (ε/2)/(t (b+1) - t a) ≤ (ε/2)/(t (a+1) - t a) := by gcongr
    refine le_trans ?_ (sub_le_sub_left this _)
    rw [← mul_div_assoc, div_le_iff₀ la, sub_mul, div_mul_cancel₀ _ la.ne']
    linarith
  have h6 : dir w a * w b + (ε/2)/(t (b+1) - t a) ≤
      dir w a * ((∫ x in t b..t (b+1), f x)/(t (b+1) - t b)) := by
    have : (ε/2)/(t (b+1) - t a) ≤ (ε/2)/(t (b+1) - t b) := by gcongr
    refine le_trans (add_le_add_right this _) ?_
    rw [← mul_div_assoc, le_div_iff₀ lb, add_mul, div_mul_cancel₀ _ lb.ne']
    linarith
  have h7 : ε/(t (b+1) - t a) = (ε/2)/(t (b+1) - t a) + (ε/2)/(t (b+1) - t a) := by ring
  rw [h7, mul_sub]; linarith

/-- The gain over the drift c. -/
theorem ends_drift (c : ℝ) : ε/(t (b+1) - t a) ≤
    dir w a * (c * ((t b + t (b+1))/2 - (t a + t (a+1))/2)) +
      2 * ∫ x in t a..t (b+1), |deriv f x - c| := by
  have hm := H.lt_m
  have hab := H.lt
  have h0 := (knot_mem T (i := a) (by omega)).1
  have h9 := (knot_mem T (i := b+1) hm).2
  have hle : t a ≤ t (b+1) := T.mono (by omega)
  have hz : t a ∈ Icc (t a) (t (b+1)) := ⟨le_rfl, hle⟩
  have h3 := ends_slope T H h hε h1 h2
  have h4 := abs_le.mp (mean_move h h0 h9 (T.mono hab.le) (T.lt b hm) le_rfl hz c)
  have h5 := abs_le.mp (mean_move h h0 h9 le_rfl (T.lt a (by omega)) (T.mono (by omega)) hz c)
  rcases dir_or w a with hd | hd <;> rw [hd] at h3 ⊢ <;> linarith [h4.1, h4.2, h5.1, h5.2]

theorem noise_short (hA : ∫ y in t a..t (b+1), |deriv f y| ≤ A * (t (b+1) - t a)) :
    1/(t (b+1) - t a)^2 ≤ 2*A/ε := by
  have h3 := ends_drift T H h hε h1 h2 0
  have hL : 0 < t (b+1) - t a := sub_pos.mpr
    ((T.lt a (by have := H.lt; have := H.lt_m; omega)).trans_le (T.mono (by have := H.lt; omega)))
  simp only [zero_mul, mul_zero, sub_zero, zero_add] at h3
  rw [div_le_iff₀ hL] at h3
  rw [div_le_div_iff₀ (by positivity) hε]
  nlinarith

theorem sign_short (hc : dir w a * c < 0)
    (hA : ∫ y in t a..t (b+1), |deriv f y - c| ≤ A * (t (b+1) - t a)) : |c| ≤ 4*A := by
  have hm := H.lt_m
  have hab := H.lt
  have h3 := ends_drift T H h hε h1 h2 c
  have hL : 0 < t (b+1) - t a := sub_pos.mpr ((T.lt a (by omega)).trans_le (T.mono (by omega)))
  have h4 : 0 ≤ ε/(t (b+1) - t a) := by positivity
  have h5 : t (a+1) ≤ t b := T.mono hab
  have h6 : dir w a * c = -|c| := by
    have h7 : |dir w a * c| = |c| := by
      rw [abs_mul]; rcases dir_or w a with hd | hd <;> rw [hd] <;> simp
    rw [← h7, abs_of_neg hc, neg_neg]
  rw [← mul_assoc, h6] at h3
  have h7 := abs_nonneg c
  have h8 : (t (b+1) - t a)/2 ≤ (t b + t (b+1))/2 - (t a + t (a+1))/2 := by linarith
  have h9 := mul_le_mul_of_nonneg_left h8 h7
  by_contra! h10
  nlinarith

end

/-- **The sign.** If the slope at x has the other sign then it is small. -/
theorem sign_bound (T : Taut (upCdf X) (loCdf X) S ε m t w) (H : Stretch m w a b) (h : H1Density f)
    (hε : 0 < ε) (hlam : 0 < lam)
    (hsh : t (b+1) - t a ≤ lam → gapErr f X (t a) (t (a+1)) ≤ ε/2 ∧
      gapErr f X (t b) (t (b+1)) ≤ ε/2)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, |S x - prim f x| ≤ g) (hx : x ∈ Icc (t a) (t (b+1)))
    (hA : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → v - u ≤ lam → x ∈ Icc u v →
      ∫ y in u..v, |deriv f y - deriv f x| ≤ A * (v-u)) (hA0 : 0 ≤ A)
    (hc : dir w a * deriv f x < 0) : |deriv f x| ≤ 4*A + 36*g/lam^2 := by
  have hm := H.lt_m
  have hab := H.lt
  have h0 := (knot_mem T (i := a) (by omega)).1
  have h9 := (knot_mem T (i := b+1) hm).2
  have hL : t a < t (b+1) := (T.lt a (by omega)).trans_le (T.mono (by omega))
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hg 0 ⟨le_rfl, zero_le_one⟩)
  rcases le_or_gt (t (b+1) - t a) lam with hs | hs
  · have h1 := sign_short T H h hε (hsh hs).1 (hsh hs).2 hc (hA _ _ h0 hL h9 hs hx)
    have : 0 ≤ 36*g/lam^2 := by positivity
    linarith
  · set u := min x (t (b+1) - lam)
    have hu1 : t a ≤ u := le_min hx.1 (by linarith)
    have hu2 : u + lam ≤ t (b+1) := by linarith [min_le_right x (t (b+1) - lam)]
    have hxu : x ∈ Icc u (u+lam) := by
      refine ⟨min_le_left _ _, ?_⟩
      rcases min_cases x (t (b+1) - lam) with h1 | h1
      · simp only [u]; rw [h1.1]; linarith
      · simp only [u]; rw [h1.1]; linarith [hx.2]
    have h1 := sign_trend T H h hg hu1 (by linarith : u < u+lam) hu2
    have h2 := trend_sub h (h0.trans hu1) (by linarith : u < u+lam) (hu2.trans h9) (deriv f x)
    have h3 := hA u (u+lam) (h0.trans hu1) (by linarith) (hu2.trans h9) (by linarith) hxu
    rw [add_sub_cancel_left] at h1 h2 h3
    have h4 : 3/(2*lam) * (∫ y in u..(u+lam), |deriv f y - deriv f x|) ≤ 3/2*A := by
      calc _ ≤ 3/(2*lam)*(A*lam) := by gcongr
        _ = _ := by field_simp
    have h5 := abs_le.mp (h2.trans h4)
    rcases dir_or w a with hd | hd <;> rw [hd] at h1 hc
    · rw [abs_of_neg (by linarith)]; linarith [h5.1, h5.2]
    · rw [abs_of_pos (by linarith)]; linarith [h5.1, h5.2]

/-- **The slope in a long piece.** -/
theorem long_bound (T : Taut (upCdf X) (loCdf X) S ε m t w) (h : H1Density f) (hlam : 0 < lam)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, |S x - prim f x| ≤ g) (hi : i < m) (hl : lam ≤ t (i+1) - t i)
    (hx : x ∈ Icc (t i) (t (i+1)))
    (hA : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → v - u ≤ lam → x ∈ Icc u v →
      ∫ y in u..v, |deriv f y - deriv f x| ≤ A * (v-u)) :
    |deriv f x| ≤ 3/2*A + 36*g/lam^2 := by
  have h0 := (knot_mem T hi.le).1
  have h9 := (knot_mem T (i := i+1) hi).2
  set u := min x (t (i+1) - lam)
  have hu1 : t i ≤ u := le_min hx.1 (by linarith)
  have hu2 : u + lam ≤ t (i+1) := by linarith [min_le_right x (t (i+1) - lam)]
  have hxu : x ∈ Icc u (u+lam) := by
    refine ⟨min_le_left _ _, ?_⟩
    rcases min_cases x (t (i+1) - lam) with h1 | h1
    · simp only [u]; rw [h1.1]; linarith
    · simp only [u]; rw [h1.1]; linarith [hx.2]
  have h1 := flat_trend T h hg hi hu1 (by linarith : u < u+lam) hu2
  have h2 := trend_sub h (h0.trans hu1) (by linarith : u < u+lam) (hu2.trans h9) (deriv f x)
  have h3 := hA u (u+lam) (h0.trans hu1) (by linarith) (hu2.trans h9) (by linarith) hxu
  rw [add_sub_cancel_left] at h1 h2 h3
  have h4 : 3/(2*lam) * (∫ y in u..(u+lam), |deriv f y - deriv f x|) ≤ 3/2*A := by
    calc _ ≤ 3/(2*lam)*(A*lam) := by gcongr
      _ = _ := by field_simp
  have h5 := abs_le.mp (h2.trans h4)
  have h6 := abs_le.mp h1
  rw [abs_le]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

end OracleCount.StringSlope
