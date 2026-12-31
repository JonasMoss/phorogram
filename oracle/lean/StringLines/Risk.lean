module

public import StringLines.Pick
public import StringSlope.One
public import SharpCount.BorelCompleted
public import SharpRisk.Pilot
public import JumpRisk.Fit
import Mathlib.Tactic

/-! # Histograms fitted to straight lines through averages of the taut string

`lines_rule`: for every radius r/√n and all k n with k/(log n)³ → ∞ and k³ log n n^{-1/3} → 0 there is
one measurable rule, which does not know the density. It joins the averages of the taut string over
k bins by straight lines and fits a histogram to them. For every density with a Lipschitz
derivative that is not zero on [0,1], the risk of the rule has the oracle's constant. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString SharpRisk JumpRisk SharpCount

variable {f d : ℝ → ℝ} {k : ℕ → ℕ} {σ c L H M r0 s : ℝ} {a : ℕ → ℝ}

/-! ### Limits -/

theorem rpow_zero (hs : 0 < s) (h : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => a n ^ s) atTop (𝓝 0) := by
  have := h.rpow_const (.inr hs.le); rwa [Real.zero_rpow hs.ne'] at this

/-- The length scale (log n/n)^{1/3} of a bin. -/
def scale (n : ℕ) : ℝ := (Real.log n/n)^(1/3:ℝ)

theorem scale_cube (n : ℕ) : scale n^3 = Real.log n/n := by
  have : 0 ≤ Real.log n/n := div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
  unfold scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul this]; norm_num

theorem scale_nonneg (n : ℕ) : 0 ≤ scale n :=
  Real.rpow_nonneg (div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)) _

theorem scale_sq : Tendsto (fun n : ℕ => scale n^2 * √n) atTop (𝓝 0) := by
  refine (rpow_zero (s := 1/6) (by norm_num) (log_pow_div 4)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_natCast_nonneg n
  refine (pow_left_inj₀ (by positivity) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (show 6 ≠ 0 by norm_num)).mp ?_
  calc ((Real.log n^4/n)^(1/6:ℝ))^6 = Real.log n^4/n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ = (scale n^3)^4 * (√(n:ℝ)^2)^3 := by
        rw [scale_cube, Real.sq_sqrt hn0.le]; field_simp
    _ = _ := by ring

theorem rate_split {n : ℕ} (hn : 0 < n) : (n:ℝ)^(2/3:ℝ)/n = (n:ℝ)^(-(1/3):ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  nth_rw 2 [← Real.rpow_one (n:ℝ)]
  rw [← Real.rpow_sub hn0]; norm_num

section window
variable (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n^3) atTop atTop)
  (hk2 : Tendsto (fun n : ℕ => (k n : ℝ)^3 * Real.log n * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0))

include hk1 in
theorem window_log : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ hk1
  filter_upwards [log_top.eventually_ge_atTop 1] with n hl
  have : Real.log n ≤ Real.log n^3 := le_self_pow₀ hl (by norm_num)
  gcongr

include hk1 hk2 in
theorem run_scale : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ((k n + 2) * scale n)^3) atTop (𝓝 0) := by
  have h1 := hk2.const_mul 27
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun n => by have := scale_nonneg n; positivity) ?_ h1
  filter_upwards [(window_log hk1).eventually_ge_atTop 1, log_top.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n h2 hl hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ (by linarith)] at h2
  have h3 : (k n:ℝ) + 2 ≤ 3 * k n := by linarith
  rw [mul_pow, scale_cube, ← rate_split hn]
  calc (n:ℝ)^(2/3:ℝ) * ((k n + 2)^3 * (Real.log n/n)) ≤
      (n:ℝ)^(2/3:ℝ) * ((3 * k n)^3 * (Real.log n/n)) := by gcongr
    _ = _ := by ring

end window

/-- The error scale of an average. -/
def avgScale (C : ℝ) (k : ℕ → ℕ) (n : ℕ) : ℝ := (C*(Real.log n^3/((n:ℝ)^2*k n)))^(1/6:ℝ)

theorem avgScale_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ avgScale C k n := by
  have := Real.log_natCast_nonneg n
  unfold avgScale; positivity

theorem avgScale_pow {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    C*(Real.log n^3/((n:ℝ)^2*k n)) = avgScale C k n^6 := by
  have := Real.log_natCast_nonneg n
  unfold avgScale
  rw [← Real.rpow_natCast (_ ^ (1/6:ℝ)), ← Real.rpow_mul (by positivity)]; norm_num

theorem avgScale_lim {C : ℝ} (hC : 0 ≤ C)
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n^3) atTop atTop) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * avgScale C k n^2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => C*(Real.log n^3/k n)) atTop (𝓝 0) := by
    have := (hk1.inv_tendsto_atTop.congr fun n => inv_div _ _).const_mul C
    rwa [mul_zero] at this
  refine (rpow_zero (s := 1/3) (by norm_num) h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_natCast_nonneg n
  refine (pow_left_inj₀ (by positivity) (by positivity) (show 3 ≠ 0 by norm_num)).mp ?_
  calc ((C*(Real.log n^3/k n))^(1/3:ℝ))^3 = C*(Real.log n^3/k n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    _ = (n:ℝ)^2 * (C*(Real.log n^3/((n:ℝ)^2*k n))) := by
        rcases Nat.eq_zero_or_pos (k n) with h | h
        · simp [h]
        · field_simp
    _ = ((n:ℝ)^(2/3:ℝ))^3 * avgScale C k n^6 := by
        rw [avgScale_pow hC, ← Real.rpow_natCast ((n:ℝ)^(2/3:ℝ)), ← Real.rpow_mul hn0.le]; norm_num
    _ = _ := by ring

theorem radius_lim (hr0 : 0 ≤ r0) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * √(r0/√n)^3) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => √r0^3 * (n:ℝ)^(-(1/12):ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/12 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (√r0^3)
    rwa [mul_zero] at this
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_div hr0, div_pow, Real.sqrt_eq_rpow (√(n:ℝ)), Real.sqrt_eq_rpow (n:ℝ),
    ← Real.rpow_mul hn0.le, ← Real.rpow_natCast ((n:ℝ)^(1/2*(1/2):ℝ)), ← Real.rpow_mul hn0.le,
    ← mul_div_assoc, mul_div_right_comm, ← Real.rpow_sub hn0, mul_comm]
  norm_num

/-- If n^{2/3} a³ → 0 then a → 0. -/
theorem of_cube (h0 : ∀ n, 0 ≤ a n) (h : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * a n^3) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => a n^3) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => pow_nonneg (h0 n) 3) ?_ h
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_mul_of_one_le_left (pow_nonneg (h0 n) 3)
      (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  refine (rpow_zero (s := 1/3) (by norm_num) h1).congr fun n => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (h0 n)]; norm_num

/-! ### The risk of the pilot -/

/-- The four terms of the squared error. -/
theorem error_split {u l e R : ℝ} (hl : 0 ≤ l) (hR : 0 ≤ R)
    (he : e = R + l) (he1 : e ≤ 1) :
    (u + H*l^2)^2 + 2*e*(u + L*e)^2 ≤ 6*u^2 + (2*H^2+16*L^2)*l^3 + 16*L^2*R^3 := by
  have h0 : 0 ≤ e := by linarith
  have h1 : l ≤ 1 := by linarith
  have h2 : (u + H*l^2)^2 ≤ 2*u^2 + 2*H^2*l^3 := by
    have : l^4 ≤ l^3 := pow_le_pow_of_le_one hl h1 (by norm_num)
    nlinarith [sq_nonneg (u - H*l^2), mul_le_mul_of_nonneg_left this (sq_nonneg H)]
  have h3 : e^3 ≤ 4*(R^3 + l^3) := by
    rw [he]; nlinarith [mul_nonneg (add_nonneg hR hl) (sq_nonneg (R-l))]
  have h4 : 2*e*(u + L*e)^2 ≤ 4*u^2 + 4*L^2*e^3 := by
    have h5 : (u + L*e)^2 ≤ 2*u^2 + 2*L^2*e^2 := by nlinarith [sq_nonneg (u - L*e)]
    calc 2*e*(u + L*e)^2 ≤ 2*e*(2*u^2 + 2*L^2*e^2) := by gcongr
      _ = e*(4*u^2) + 4*L^2*e^3 := by ring
      _ ≤ 1*(4*u^2) + 4*L^2*e^3 := by gcongr
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg L)]

theorem good_rare (h : H1Density f) (hk : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop) :
    Rare f fun n X => GridErr f n X ∧ NoRun f (k n) n X :=
  (gridErr_rare h).and h (runs_rare h hk)

theorem sqDist_measurable {n : ℕ} {q : (Fin n → ℝ) → ℝ → ℝ} (hq : L2Pilot q)
    (hf : ContinuousOn f (Icc 0 1)) : Measurable fun X => sqDist (q X) f := by
  have hc : Continuous (ext f) := hf.comp_continuous (by fun_prop) clip_mem
  have e : (fun X => sqDist (q X) f) = fun X => ∫ x, (q X x - ext f x)^2 ∂unitVol := by
    funext X
    unfold sqDist unitVol
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
      rw [ext_eq ⟨hx.1.le, hx.2⟩]
  rw [e]
  have h2 : Measurable (Function.uncurry fun X x => (q X x - ext f x)^2) :=
    (hq.meas.sub (hc.measurable.comp measurable_snd)).pow_const 2
  exact h2.stronglyMeasurable.integral_prod_right.measurable

/-- **The lines are accurate.** -/
theorem lines_risk (hf : H1Density f) (h : Steep f d σ c L H) (hr0 : 0 < r0)
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n^3) atTop atTop)
    (hk2 : Tendsto (fun n : ℕ => (k n : ℝ)^3 * Real.log n * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0))
    {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : ∀ n, L2Pilot (g n))
    (hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∃ S m t w,
      Taut (upCdf X) (loCdf X) S (r0/√n) m t w ∧ g n X = pilotLines n m (k n) t w) :
    PilotRisk f g := by
  obtain ⟨M, hM1, hM⟩ : ∃ M, 1 ≤ M ∧ ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (h1_contOn hf)).bddAbove
    exact ⟨max 1 M, le_max_left _ _, fun x hx => (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)⟩
  have hc := h.c0
  have hmeas (n : ℕ) : Measurable fun X => sqDist (g n X) f := sqDist_measurable (hg n) (h1_contOn hf)
  set D := 2*(1 + 6*(40*M^2+1)/c) with hD
  have hD0 : 0 < D := by positivity
  set K := 2*(40*M^2) + 4*(40*M^2)^2/c with hKdef
  have hK0 : 0 < K := by positivity
  set C := 2048*M^2*L^2 with hCdef
  have hC : 0 ≤ C := by positivity
  let b (n : ℕ) : ℝ := 6*(40*M*avgScale C k n)^2 + (2*H^2+16*L^2)*(D*((k n+2)*scale n))^3 +
    16*L^2*(D*√(r0/√n))^3
  have hb0 (n) : 0 ≤ b n := by
    have := scale_nonneg n
    have := avgScale_nonneg (k := k) hC n
    positivity
  have l1 := avgScale_lim (k := k) hC hk1
  have l2 := run_scale hk1 hk2
  have l3 := radius_lim hr0.le
  have hb : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * b n) atTop (𝓝 0) := by
    have := ((l1.const_mul (6*(40*M)^2)).add (l2.const_mul ((2*H^2+16*L^2)*D^3))).add
      (l3.const_mul (16*L^2*D^3))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [b]; ring
  have z2 := of_cube (fun n => by have := scale_nonneg n; positivity) l2
  have z3 := of_cube (fun n => Real.sqrt_nonneg _) l3
  have z1 : Tendsto scale atTop (𝓝 0) :=
    squeeze_zero scale_nonneg (fun n => le_mul_of_one_le_left (scale_nonneg n) (by
      have : (0:ℝ) ≤ k n := Nat.cast_nonneg _
      linarith)) z2
  have z4 : Tendsto (fun n : ℕ => 2*(D*√(r0/√n)) + D*((k n+2)*scale n)) atTop (𝓝 0) := by
    have := ((z3.const_mul D).const_mul 2).add (z2.const_mul D)
    simpa using this
  have hkl := window_log hk1
  obtain ⟨P, hP0, hP⟩ := good_rare hf hkl
  -- the bounds for large n
  have main : ∀ᶠ n : ℕ in atTop, (∀ᵐ X ∂sampleLaw f n, sqDist (g n X) f ≤ n ∧
      (GridErr f n X ∧ NoRun f (k n) n X → sqDist (g n X) f ≤ b n)) := by
    filter_upwards [hs, z1.eventually_le_const zero_lt_one, z4.eventually_lt_const zero_lt_one,
      (scale_sq.const_mul (K+1)).eventually_le_const (by simpa using hr0),
      hkl.eventually_gt_atTop (81*M), log_top.eventually_ge_atTop 1, eventually_ge_atTop 3,
      eventually_ge_atTop ⌈2*M⌉₊, eventually_ge_atTop ⌈M^2⌉₊] with n a1 a2 a3 a4 a5 hl hn hn1 hn2
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hsn : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn0
    have hM2 : M ≤ √n := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn2))
    have hr : 0 < scale n := by unfold scale; positivity
    rw [lt_div_iff₀ (by linarith)] at a5
    have hεR : r0/√(n:ℝ) = √(r0/√n)^2 := (Real.sq_sqrt (by positivity)).symm
    have a4' : (K+1)*scale n^2 ≤ r0/√n := by rw [le_div_iff₀ hsn]; linarith
    have hsq : 0 < scale n^2 := by positivity
    have hε : K*scale n^2 < r0/√n := by linarith
    have hrR : scale n ≤ √(r0/√n) := Real.le_sqrt_of_sq_le (by nlinarith)
    filter_upwards [a1, sample_regular hf n] with X ⟨S, m, t, w, T, e⟩ hX
    refine ⟨?_, fun hG => ?_⟩
    · have h1 := sqDist_ends (g := g n X) (f := f) (a := √n) (b := 0) (E := 0) le_rfl fun x hx => by
        left
        have h2 := pilotLines_mem n m (k n) t w x
        have h3 := hf.nonneg x hx
        rw [e, abs_le]; constructor <;> linarith [h2.1, h2.2, hM x hx]
      rw [Real.sq_sqrt hn0.le] at h1; linarith
    · have hη := avgScale_nonneg (k := k) hC n
      have h1 := good_bound T h hf hM hM1 hn ((Nat.le_ceil _).trans (by exact_mod_cast hn1)) hM2
        ⟨reg_injective hX.1, hG.1, hG.2⟩ a5 hr a2 (scale_cube n) hrR hεR hε hη
        (avgScale_pow hC n).le hD (by linarith)
      rw [e]
      refine h1.trans ?_
      have hk0 : (0:ℝ) ≤ k n := Nat.cast_nonneg _
      have hR0 : 0 ≤ D*√(r0/√n) := by positivity
      have h2 : (k n+1)*(D*scale n) ≤ D*((k n+2)*scale n) := by nlinarith [mul_pos hD0 hr]
      have h3 := error_split (H := H) (L := L) (u := 40*M*avgScale C k n)
        (l := (k n+1)*(D*scale n)) (R := D*√(r0/√n)) (by positivity) hR0 rfl
        (by linarith)
      refine h3.trans ?_
      have h4 : ((k n+1)*(D*scale n))^3 ≤ (D*((k n+2)*scale n))^3 := by gcongr
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*H^2+16*L^2 by positivity)
      simp only [b]; linarith
  have hint : ∀ᶠ n : ℕ in atTop, Integrable (fun X => sqDist (g n X) f) (sampleLaw f n) := by
    filter_upwards [main] with n hn
    have := sampleLaw_prob hf n
    refine Integrable.of_bound (hmeas n).aestronglyMeasurable (n:ℝ) (hn.mono fun X hX => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sqDist_nonneg _ _)]; exact hX.1
  refine ⟨hg, hint, ?_⟩
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * b n + P * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) := by
    have := hb.add (((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul P)
    simpa using this
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (by positivity)
    (integral_nonneg fun _ => sqDist_nonneg _ _)) ?_ h1
  filter_upwards [main, hint, hP, eventually_gt_atTop 0] with n hn hi hp hn1
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have := sampleLaw_prob hf n
  let Bad : Set (Fin n → ℝ) := toMeasurable (sampleLaw f n) {X | ¬ (GridErr f n X ∧ NoRun f (k n) n X)}
  have hBad : MeasurableSet Bad := measurableSet_toMeasurable _ _
  have hBp : (sampleLaw f n).real Bad ≤ P/(n:ℝ)^2 := by
    rw [Measure.real, measure_toMeasurable]; exact hp
  have h2 : ∫ X, sqDist (g n X) f ∂sampleLaw f n ≤
      ∫ X, (b n + Bad.indicator (fun _ => (n:ℝ)) X) ∂sampleLaw f n := by
    refine integral_mono_ae hi ((integrable_const _).add ((integrable_const _).indicator hBad)) ?_
    filter_upwards [hn] with X hX
    by_cases hB : X ∈ Bad
    · rw [indicator_of_mem hB]; linarith [hX.1, hb0 n]
    · rw [indicator_of_notMem hB, add_zero]
      exact hX.2 (not_not.mp fun h' => hB (subset_toMeasurable _ _ h'))
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hBad), integral_const,
    integral_indicator hBad, setIntegral_const, probReal_univ, one_smul, smul_eq_mul] at h2
  calc _ ≤ (n:ℝ)^(2/3:ℝ) * (b n + P/(n:ℝ)^2*n) := by gcongr; exact h2.trans (by gcongr)
    _ = (n:ℝ)^(2/3:ℝ) * b n + P * ((n:ℝ)^(2/3:ℝ)/n) := by field_simp
    _ = _ := by rw [rate_split hn1]

/-- A function with a Lipschitz derivative without zeros on [0,1] is steep. -/
theorem exists_steep (hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (d x) (Icc 0 1) x)
    (hH : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |d x - d y| ≤ H * |x-y|)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, d x ≠ 0) : ∃ σ c L H, Steep f d σ c L H := by
  have hc : ContinuousOn d (Icc 0 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (max H 0).toNNReal) fun x hx y hy => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hH x hx y hy).trans (by gcongr; exact le_max_left _ _)
  have h1 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ Icc (0:ℝ) 1, 0 < σ * d x := by
    have iv {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ∉ uIcc (d 0) (d x) := fun h => by
      obtain ⟨y, hy, e⟩ := intermediate_value_uIcc (hc.mono ((convex_Icc (0:ℝ) 1).ordConnected.uIcc_subset h1 hx)) h
      exact h0 y ((convex_Icc (0:ℝ) 1).ordConnected.uIcc_subset h1 hx hy) e
    rcases lt_or_gt_of_ne (h0 0 h1) with h | h
    · refine ⟨-1, .inr rfl, fun x hx => ?_⟩
      by_contra! h2
      exact iv hx (mem_uIcc.mpr (.inl ⟨h.le, by linarith⟩))
    · refine ⟨1, .inl rfl, fun x hx => ?_⟩
      by_contra! h2
      exact iv hx (mem_uIcc.mpr (.inr ⟨by linarith, h.le⟩))
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h1⟩ (hc.const_smul σ)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨σ, σ * d x, L, max H 0, hσ, hs x hx, le_max_right _ _, hd, fun y hy => hmin hy, hL,
    fun y hy z hz => (hH y hy z hz).trans (by gcongr; exact le_max_left _ _)⟩

/-- **One rule from straight lines through averages of the taut string.** -/
theorem lines_rule {r : ℝ} (hr : 0 < r)
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n^3) atTop atTop)
    (hk2 : Tendsto (fun n : ℕ => (k n : ℝ)^3 * Real.log n * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
      (∀ n, L2Pilot (g n)) ∧ (∀ n, CountableRule (B n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, TautString.Good X → ∃ S m t w,
        Taut (upCdf X) (loCdf X) S (r/√n) m t w ∧ g n X = pilotLines n m (k n) t w) ∧
      (∀ n X, PilotNear (g n X) X (B n X) (τ n)) ∧
      ∀ (f d : ℝ → ℝ) (H : ℝ), H1Density f →
        (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (d x) (Icc 0 1) x) →
        (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |d x - d y| ≤ H * |x-y|) →
        (∀ x ∈ Icc (0:ℝ) 1, d x ≠ 0) →
        (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
          (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  have key (n : ℕ) : ∃ g : (Fin n → ℝ) → ℝ → ℝ, L2Pilot g ∧
      (0 < n ∧ 1/(n:ℝ) ≤ 2*(r/√n) → ∀ X, TautString.Good X → ∃ S m t w,
        Taut (upCdf X) (loCdf X) S (r/√n) m t w ∧ g X = pilotLines n m (k n) t w) := by
    by_cases h : 0 < n ∧ 1/(n:ℝ) ≤ 2*(r/√n)
    · obtain ⟨g, h1, h2⟩ := exists_lines h.1 h.2 (k n)
      exact ⟨g, h1, fun _ => h2⟩
    · exact ⟨fun _ _ => 0, ⟨measurable_const, fun _ => MemLp.zero⟩, fun h' => absurd h' h⟩
  choose g hg hs using key
  have hs' : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, TautString.Good X → ∃ S m t w,
      Taut (upCdf X) (loCdf X) S (r/√n) m t w ∧ g n X = pilotLines n m (k n) t w :=
    (radius_ok hr).mono fun n hn => hs n hn
  choose B hB hN using fun n => exists_near_rule (hg n) (hτ0 n)
  refine ⟨g, B, hg, hB, hs', hN, fun f d H hf hd hH h0 => ?_⟩
  obtain ⟨σ, c, L, H, h⟩ := exists_steep hd hH h0
  refine pilot_sharp_risk hf (lines_risk hf h hr hk1 hk2 hg (hs'.mono fun n hn => ?_))
    (fun n => (hτ0 n).le) hτ (fun n => ae_of_all _ (hN n)) fun n =>
    ((hB n).measurable_comp fun b => measurable_histLoss_fixed (h1_contOn hf) b).aestronglyMeasurable
  filter_upwards [sample_regular hf n] with X hX
  exact hn X ⟨reg_injective hX.1, hX.1.mem⟩

/-! ### A concrete rule -/

/-- k = n^{1/10}, rounded up. -/
def tenth (n : ℕ) : ℕ := ⌈(n:ℝ)^(1/10:ℝ)⌉₊

theorem tenth_ok : Tendsto (fun n => (tenth n : ℝ) / Real.log n^3) atTop atTop ∧
    Tendsto (fun n : ℕ => (tenth n : ℝ)^3 * Real.log n * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) := by
  have hlog {p : ℝ} (hp : 0 < p) : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^p) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  constructor
  · have h0 : Tendsto (fun n : ℕ => (Real.log n / (n:ℝ)^(1/30:ℝ))^3) atTop (𝓝 0) := by
      have := (hlog (show (0:ℝ) < 1/30 by norm_num)).pow 3
      rwa [zero_pow (by norm_num)] at this
    have h1 : Tendsto (fun n : ℕ => ((Real.log n / (n:ℝ)^(1/30:ℝ))^3)⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩)
      filter_upwards [eventually_ge_atTop 2] with n hn
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      exact pow_pos (div_pos (Real.log_pos (by linarith)) (by positivity)) 3
    refine tendsto_atTop_mono (fun n => ?_) h1
    have hl := Real.log_natCast_nonneg n
    have e : ((n:ℝ)^(1/30:ℝ))^3 = (n:ℝ)^(1/10:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    rw [div_pow, inv_div, e]
    gcongr
    exact Nat.le_ceil _
  · have h1 := (hlog (show (0:ℝ) < 1/30 by norm_num)).const_mul 8
    rw [mul_zero] at h1
    refine squeeze_zero' (.of_forall fun n => by
      have := Real.log_natCast_nonneg n; positivity) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hl := Real.log_natCast_nonneg n
    have h2 : (1:ℝ) ≤ (n:ℝ)^(1/10:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have h3 : (tenth n : ℝ) ≤ 2*(n:ℝ)^(1/10:ℝ) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(1/10:ℝ) by positivity)
      unfold tenth; linarith
    have e : ((n:ℝ)^(1/10:ℝ))^3 * (n:ℝ)^(-(1/3):ℝ) = ((n:ℝ)^(1/30:ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0, ← Real.rpow_neg hn0.le]
      norm_num
    calc _ ≤ (2*(n:ℝ)^(1/10:ℝ))^3 * Real.log n * (n:ℝ)^(-(1/3):ℝ) := by gcongr
      _ = 8*Real.log n*(((n:ℝ)^(1/10:ℝ))^3 * (n:ℝ)^(-(1/3):ℝ)) := by ring
      _ = _ := by rw [e]; ring

end OracleCount.StringLines
