module

public import NoUniform.BallTube
public import NoUniform.BallRepair
public import NoUniform.Event
import Mathlib.Tactic

/-! # Bumps with signs on a density with a linear piece

The base density f₁ is any density in H¹[0,1] that is linear with slope b on an interval of length
4r, with values between 3/4 and 3/2 there. The bumps lie in the middle half of this interval.
Elsewhere f₁ is arbitrary, and zeros are allowed. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform
open GeneralPilot

/-! ### A change of a density -/

/-- The derivative of a change on (0,1]. -/
theorem deriv_change {f ψ : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hψ : AbsolutelyContinuousOnInterval ψ 0 1) : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
      deriv (fun x => f x + ψ x) x = deriv f x + deriv ψ x := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hf.ae_differentiableAt, hψ.ae_differentiableAt] with x h1 h2 hx
  have hx : x ∈ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx
  exact deriv_fun_add (h1 hx) (h2 hx)

/-- A density plus a function in H¹ with integral zero, and its energy. -/
theorem add_h1 {f ψ : ℝ → ℝ} (h : H1Density f) (hψ : AbsolutelyContinuousOnInterval ψ 0 1)
    (hs : IntervalIntegrable (fun x => deriv ψ x ^ 2) volume 0 1)
    (hm : ∫ x in (0:ℝ)..1, ψ x = 0) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x + ψ x) :
    H1Density (fun x => f x + ψ x) ∧ ∫ x in (0:ℝ)..1, deriv (fun x => f x + ψ x) x ^ 2 ≤
      2*(∫ x in (0:ℝ)..1, deriv f x ^ 2) + 2*∫ x in (0:ℝ)..1, deriv ψ x ^ 2 := by
  have hi := (h.sq.const_mul 2).add (hs.const_mul 2)
  have hb : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
      deriv (fun x => f x + ψ x) x ^ 2 ≤ 2*deriv f x ^ 2 + 2*deriv ψ x ^ 2 := by
    filter_upwards [deriv_change h.ac hψ] with x hx
    rw [hx]; nlinarith [sq_nonneg (deriv f x - deriv ψ x)]
  have hs' : IntervalIntegrable (fun x => deriv (fun x => f x + ψ x) x ^ 2) volume 0 1 := by
    refine hi.mono_fun ((measurable_deriv _).pow_const 2).aestronglyMeasurable ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hx
  refine ⟨⟨h.ac.add hψ, hs', h0, ?_⟩, ?_⟩
  · rw [intervalIntegral.integral_add h.ac.continuousOn.intervalIntegrable
      hψ.continuousOn.intervalIntegrable, h.mass, hm, add_zero]
  · refine (intervalIntegral.integral_mono_ae_restrict zero_le_one hs' hi ?_).trans_eq ?_
    · rw [← restrict_Ioc_eq_restrict_Icc]; exact hb
    · rw [intervalIntegral.integral_add (h.sq.const_mul 2) (hs.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem lip_ac {φ : ℝ → ℝ} {C : NNReal} (hφ : LipschitzWith C φ) (p q : ℝ) :
    AbsolutelyContinuousOnInterval φ p q :=
  (hφ.lipschitzOnWith (s := uIcc p q)).absolutelyContinuousOnInterval

theorem lip_deriv {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (x : ℝ) : deriv φ x ^ 2 ≤ 1 := by
  have h := norm_deriv_le_of_lipschitz hφ (x₀ := x)
  rw [NNReal.coe_one, Real.norm_eq_abs] at h
  exact (sq_le_one_iff_abs_le_one _).mpr h

/-- The case of a Lipschitz function. -/
theorem add_lip {f φ : ℝ → ℝ} (h : H1Density f) (hφ : LipschitzWith 1 φ)
    (hm : ∫ x in (0:ℝ)..1, φ x = 0) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x + φ x) :
    H1Density (fun x => f x + φ x) ∧ ∫ x in (0:ℝ)..1, deriv (fun x => f x + φ x) x ^ 2 ≤
      2*(∫ x in (0:ℝ)..1, deriv f x ^ 2) + 2 := by
  have hs : IntervalIntegrable (fun x => deriv φ x ^ 2) volume 0 1 :=
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun
      ((measurable_deriv _).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
        change ‖deriv φ x ^ 2‖ ≤ ‖(1:ℝ)‖
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_one]; exact lip_deriv hφ x)
  obtain ⟨h1, h2⟩ := add_h1 h (lip_ac hφ 0 1) hs hm h0
  have h3 := intervalIntegral.integral_mono_on zero_le_one hs
    (intervalIntegrable_const (c := (1:ℝ))) fun x _ => lip_deriv hφ x
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at h3
  exact ⟨h1, by linarith⟩

/-! ### The family -/

/-- The density f₁ is linear with slope b on [lo, lo+4r], and k is its value at lo. -/
structure Flat (f₁ : ℝ → ℝ) (lo r b k : ℝ) : Prop where
  h1 : H1Density f₁
  ext : ext f₁ = f₁
  lo0 : 0 ≤ lo
  r0 : 0 < r
  r1 : 4*r ≤ 1/4
  hi1 : lo + 4*r ≤ 1
  lin : ∀ t ∈ Icc lo (lo+4*r), f₁ t = k + b*(t-lo)
  low : ∀ t ∈ Icc lo (lo+4*r), 3/4 ≤ f₁ t
  up : ∀ t ∈ Icc lo (lo+4*r), f₁ t ≤ 3/2

variable {M n : ℕ} {f₁ : ℝ → ℝ} {lo r k A D b l y t : ℝ} {σ : Fin M → Bool} {j : Fin M}

theorem Flat.dens (F : Flat f₁ lo r b k) : Dens f₁ ((Ioc (0:ℝ) 1).indicator (deriv f₁)) := by
  have := F.h1.dens; rwa [F.ext] at this

/-- The bumps with signs σ, from the point z on. -/
def bumps (z A D b l : ℝ) (σ : Fin M → Bool) (t : ℝ) : ℝ := A*b*l*signed bump D l σ (t-z)

/-- The density with signs σ. -/
def ball (f₁ : ℝ → ℝ) (lo r A D b l : ℝ) (σ : Fin M → Bool) (t : ℝ) : ℝ :=
  f₁ t + bumps (lo+r) A D b l σ t

/-- The conditions on the numbers. -/
structure Fits (M : ℕ) (r A D b l : ℝ) : Prop where
  good : Good M A D b l
  fit : M*(D*l) ≤ 2*r

theorem Fits.pt_le (G : Fits M r A D b l) (i : Fin M) : pt D l i + D*l ≤ 2*r := by
  have h1 : (i:ℝ) + 1 ≤ M := by exact_mod_cast i.isLt
  have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D*l from mul_nonneg G.good.D0 G.good.l0.le)
  unfold pt; linarith [G.fit]

/-- All copies live in the middle half. -/
theorem Fits.outside (G : Fits M r A D b l) {g : ℝ → ℝ} (hg : Short g) (σ : Fin M → Bool)
    (h : t ≤ lo+r ∨ lo+3*r ≤ t) : signed g D l σ (t-(lo+r)) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra h0
  have h1 := hg.mem G.good.l0 (right_ne_zero_of_mul h0)
  have h2 := pt_nonneg G.good.D0 G.good.l0 i
  have h3 := G.pt_le i
  have h4 := mul_le_mul_of_nonneg_right G.good.D2 G.good.l0.le
  rcases h with h | h <;> linarith

theorem Fits.bumps_out (G : Fits M r A D b l) (σ : Fin M → Bool) (h : t ≤ lo+r ∨ lo+3*r ≤ t) :
    bumps (lo+r) A D b l σ t = 0 := by
  rw [bumps, G.outside bump_short σ h, mul_zero]

theorem Fits.bumps_abs (G : Fits M r A D b l) (z : ℝ) (σ : Fin M → Bool) (t : ℝ) :
    |bumps z A D b l σ t| ≤ l/16 := by
  have hl := G.good.l0
  have hb := G.good.b0
  have hA := G.good.A1
  have h3 : 0 ≤ A*b*l := by positivity
  rw [bumps, abs_mul, abs_of_nonneg h3]
  have h1 := mul_le_mul_of_nonneg_left
    (bump_short.bound G.good.D2 hl (by norm_num) bump_abs σ (t-z)) h3
  have h2 := mul_le_mul_of_nonneg_right G.good.b1 hl.le
  have := mul_pos hb hl
  linarith

theorem Fits.bumps_lip (G : Fits M r A D b l) (z : ℝ) (σ : Fin M → Bool) :
    LipschitzWith 1 (bumps z A D b l σ) := by
  have hl := G.good.l0
  have hb := G.good.b0
  have hA := G.good.A1
  refine LipschitzWith.of_dist_le_mul fun t u => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, bumps, bumps, ← mul_sub, abs_mul,
    abs_of_nonneg (show 0 ≤ A*b*l by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (signed_lip G.good.D2 hl σ (t-z) (u-z))
    (show 0 ≤ A*b*l by positivity)
  rw [sub_sub_sub_cancel_right] at h1
  have e : A*b*l*(24*|t-u|/l) = (b*(24*A))*|t-u| := by field_simp
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_right (show b*(24*A) ≤ 1 by linarith [G.good.b1])
    (abs_nonneg (t-u))
  linarith

theorem ball_cont (F : Flat f₁ lo r b k) (σ : Fin M → Bool) :
    Continuous (ball f₁ lo r A D b l σ) :=
  F.dens.cont.add (((signed_cont bump_cont σ).comp (by fun_prop)).const_mul _)

/-- Bounds on the linear piece. -/
theorem Fits.ball_mem (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool)
    (ht : t ∈ Icc lo (lo+4*r)) :
    1/2 ≤ ball f₁ lo r A D b l σ t ∧ ball f₁ lo r A D b l σ t ≤ 2 := by
  have h1 := abs_le.mp (G.bumps_abs (lo+r) σ t)
  have := G.good.l1
  have := F.low t ht
  have := F.up t ht
  unfold ball
  constructor <;> linarith

theorem Fits.bumps_ne (G : Fits M r A D b l) (F : Flat f₁ lo r b k)
    (h : bumps (lo+r) A D b l σ t ≠ 0) : t ∈ Icc lo (lo+4*r) := by
  have := F.r0
  by_contra h1
  refine h (G.bumps_out σ ?_)
  by_contra! h2
  exact h1 ⟨by linarith, by linarith⟩

theorem Fits.ball_nonneg (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) (t : ℝ) :
    0 ≤ ball f₁ lo r A D b l σ t := by
  by_cases h : bumps (lo+r) A D b l σ t = 0
  · rw [ball, h, add_zero]; exact F.dens.nonneg t
  · linarith [(G.ball_mem F σ (G.bumps_ne F h)).1]

/-- The distribution functions. -/
theorem Fits.prim_ball (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) (t : ℝ) :
    prim (ball f₁ lo r A D b l σ) t = prim f₁ t + A*b*l^2*signed rise D l σ (t-(lo+r)) := by
  have hl := G.good.l0
  have h (u : ℝ) : HasDerivAt (fun u => A*b*l^2*signed rise D l σ (u-(lo+r)))
      (bumps (lo+r) A D b l σ u) u := by
    have h1 : HasDerivAt (fun u => signed rise D l σ (u-(lo+r)))
        (∑ i, sg (σ i) * (bump ((u-(lo+r) - pt D l i)/l) / l)) u := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
      refine ((rise_deriv _).comp u ((((hasDerivAt_id u).sub_const (lo+r)).sub_const
        (pt D l i)).div_const l)) |>.congr_deriv ?_
      simp [div_eq_mul_inv]
    refine (h1.const_mul _).congr_deriv ?_
    rw [bumps, signed, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hc := (G.bumps_lip (lo+r) σ).continuous
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun u _ => h u)
    (hc.intervalIntegrable _ _)
  rw [G.outside (t := 0) rise_short σ (.inl (by linarith [F.lo0, F.r0])), mul_zero, sub_zero] at h2
  rw [prim, prim, ← h2]
  exact intervalIntegral.integral_add (F.dens.cont.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

/-- Each member is a density in H¹[0,1], and its energy is bounded. -/
theorem Fits.ball_h1 (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) :
    H1Density (ball f₁ lo r A D b l σ) ∧
      ∫ x in (0:ℝ)..1, deriv (ball f₁ lo r A D b l σ) x ^ 2 ≤
        2*(∫ x in (0:ℝ)..1, deriv f₁ x ^ 2) + 2 := by
  refine add_lip F.h1 (G.bumps_lip _ σ) ?_ fun x _ => G.ball_nonneg F σ x
  have h1 := G.prim_ball F σ 1
  have h2 : prim (ball f₁ lo r A D b l σ) 1 =
      prim f₁ 1 + ∫ x in (0:ℝ)..1, bumps (lo+r) A D b l σ x :=
    intervalIntegral.integral_add (F.dens.cont.intervalIntegrable _ _)
      ((G.bumps_lip (lo+r) σ).continuous.intervalIntegrable _ _)
  rw [G.outside (t := 1) rise_short σ (.inr (by linarith [F.hi1, F.r0])), mul_zero] at h1
  linarith

theorem Fits.ball_ext (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) :
    ext (ball f₁ lo r A D b l σ) = ball f₁ lo r A D b l σ := by
  have h0 := F.lo0
  have h1 := F.hi1
  have hr := F.r0
  funext t
  have e : f₁ (clip t) = f₁ t := congrFun F.ext t
  change f₁ (clip t) + bumps (lo+r) A D b l σ (clip t) = f₁ t + bumps (lo+r) A D b l σ t
  rw [e]
  congr 1
  rcases le_total t 0 with h | h
  · rw [clip_of_le h, G.bumps_out σ (.inl (by linarith)), G.bumps_out σ (.inl (by linarith))]
  rcases le_total t 1 with h' | h'
  · rw [clip_of_mem h h']
  · rw [clip_of_ge h', G.bumps_out σ (.inr (by linarith)), G.bumps_out σ (.inr (by linarith))]

theorem Fits.dens (G : Fits M r A D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) :
    Dens (ball f₁ lo r A D b l σ) ((Ioc (0:ℝ) 1).indicator (deriv (ball f₁ lo r A D b l σ))) := by
  have := (G.ball_h1 F σ).1.dens
  rwa [G.ball_ext F σ] at this

/-! ### The event around a bump -/

/-- The count errors around the point j are typical for the sign +. -/
def TypicalOn (f₁ : ℝ → ℝ) (lo r y D b l : ℝ) (j : Fin M) (X : Fin n → ℝ) : Prop :=
  ∀ t ∈ Icc lo (lo+4*r), |cdfErr f₁ X t - cdfErr f₁ X (lo+r+pt D l j) -
      y^3*b*l^2*rise ((t - (lo+r+pt D l j))/l)| ≤
    b*l^2*((y^3 + y^2*(|t - (lo+r+pt D l j)|/l))/200)

/-- Count errors for a member and for the base. -/
theorem Fits.err (G : Fits M r (y^3) D b l) (F : Flat f₁ lo r b k) (σ : Fin M → Bool) (j : Fin M)
    (X : Fin n → ℝ) (t : ℝ) : cdfErr (ball f₁ lo r (y^3) D b l σ) X t -
      cdfErr (ball f₁ lo r (y^3) D b l σ) X (lo+r+pt D l j) =
      cdfErr f₁ X t - cdfErr f₁ X (lo+r+pt D l j) - y^3*b*l^2*signed rise D l σ (t-(lo+r)) := by
  rw [cdfErr, cdfErr, cdfErr, cdfErr, G.prim_ball F, G.prim_ball F, add_sub_cancel_left,
    signed_pt G.good]; ring

theorem copies_at (G : Good M (y^3) D b l) (hy : 32 ≤ y) (hD : 400*y+2 ≤ D) (σ : Fin M → Bool)
    (j : Fin M) (z t : ℝ) :
    y^3*|signed rise D l σ (t-z) - sg (σ j)*rise ((t - (z+pt D l j))/l)| ≤
      y^2*(|t - (z+pt D l j)|/l)/400 := by
  have := copies G hy hD σ j (t-z)
  rwa [sub_sub] at this

/-- The tube of a member with the sign + at j lies in the event. -/
theorem typical_on (G : Fits M r (y^3) D b l) (F : Flat f₁ lo r b k) (hy : 32 ≤ y)
    (hD : 400*y+2 ≤ D) (hσ : σ j = true) {X : Fin n → ℝ} (h : ∀ t ∈ Icc lo (lo+4*r),
      |cdfErr (ball f₁ lo r (y^3) D b l σ) X t -
        cdfErr (ball f₁ lo r (y^3) D b l σ) X (lo+r+pt D l j)| ≤
        b*l^2*((y^3 + y^2*(|t - (lo+r+pt D l j)|/l))/400)) : TypicalOn f₁ lo r y D b l j X := by
  intro t ht
  have h1 := h t ht
  have h2 := copies_at G.good hy hD σ j (lo+r) t
  have hb := G.good.b0
  have hl := G.good.l0
  rw [G.err F] at h1
  rw [hσ, show sg true = 1 from rfl, one_mul] at h2
  set x := lo+r+pt D l j
  set R := rise ((t - x)/l)
  set S := signed rise D l σ (t-(lo+r))
  have e : cdfErr f₁ X t - cdfErr f₁ X x - y^3*b*l^2*R =
      (cdfErr f₁ X t - cdfErr f₁ X x - y^3*b*l^2*S) + b*l^2*(y^3*(S - R)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (b*l^2), abs_mul (y^3), abs_of_pos (show 0 < b*l^2 by positivity),
    abs_of_pos (show 0 < y^3 by positivity)]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ b*l^2 by positivity)
  have h4 : 0 ≤ b*l^2*y^3 := by positivity
  linarith

/-- The distribution function of the base is quadratic on the linear piece. -/
theorem Flat.prim_lin (F : Flat f₁ lo r b k) (ht : t ∈ Icc lo (lo+4*r)) :
    prim f₁ t = prim f₁ lo + (k*(t-lo) + b*(t-lo)^2/2) := by
  have h (u : ℝ) : HasDerivAt (fun u : ℝ => k*(u-lo) + b*(u-lo)^2/2) (k + b*(u-lo)) u := by
    refine ((((hasDerivAt_id u).sub_const lo).const_mul k).add
      (((((hasDerivAt_id u).sub_const lo).pow 2).const_mul b).div_const 2)).congr_deriv ?_
    simp; ring
  have h1 := prim_sub F.dens.cont lo t
  rw [intervalIntegral.integral_congr (g := fun u => k + b*(u-lo)) fun u hu => by
    rw [uIcc_of_le ht.1] at hu; exact F.lin u ⟨hu.1, hu.2.trans ht.2⟩,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h1
  linarith

/-- On the event the sample has a window at j for each member. -/
theorem site_of_typical (G : Fits M r (y^3) D b l) (F : Flat f₁ lo r b k) (hy : 32 ≤ y)
    (hD : 400*y+2 ≤ D) (σ : Fin M → Bool) {X : Fin n → ℝ} (h : TypicalOn f₁ lo r y D b l j X) :
    Site lo (lo+4*r) (ball f₁ lo r (y^3) D b l σ) X (lo+r+pt D l j) l b y
      (k + b*(r+pt D l j)) (σ j) := by
  have hb := G.good.b0
  have hl := G.good.l0
  have hr := F.r0
  have hx0 := pt_nonneg G.good.D0 hl j
  have hx1 := G.pt_le j
  have hx2 := mul_le_mul_of_nonneg_right G.good.D5 hl.le
  refine ⟨ball_cont F σ, hl, hb, hy, by linarith, by linarith, fun t h1 h2 h0 => ?_,
    fun p q hp hpq hq => ?_, fun t h0 h1 hc => ?_⟩
  · have h3 : |t - (lo+r) - pt D l j| ≤ (D-2)*l := by
      have := mul_le_mul_of_nonneg_right (show 3 ≤ D-2 by linarith) hl.le
      rw [abs_le]; constructor <;> linarith
    rw [ball, bumps, bump_short.near G.good.D2 hl σ j h3, F.lin t ⟨h0, by linarith⟩, sub_sub]
    unfold sg; ring
  · have hm : (p+q)/2 ∈ Icc lo (lo+4*r) := ⟨by linarith, by linarith⟩
    rw [G.prim_ball F, G.prim_ball F, G.prim_ball F, F.prim_lin ⟨hp, hpq.trans hq⟩,
      F.prim_lin ⟨hp.trans hpq, hq⟩, F.prim_lin hm]
    have a (t : ℝ) := abs_le.mp (rise_short.bound G.good.D2 hl zero_le_one rise_abs σ t)
    set u := signed rise D l σ (q-(lo+r))
    set v := signed rise D l σ ((p+q)/2-(lo+r))
    set w := signed rise D l σ (p-(lo+r))
    have h4 : |u - 2*v + w| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith [(a (q-(lo+r))).1, (a (q-(lo+r))).2, (a (p-(lo+r))).1,
        (a (p-(lo+r))).2, (a ((p+q)/2-(lo+r))).1, (a ((p+q)/2-(lo+r))).2]
    have hc : 0 < y^3*(b*l^2) := by positivity
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h4 hc.le).trans_eq (by ring))
    rw [← abs_of_pos hc, ← abs_mul]
    congr 1; ring
  · have h2 := copies_at G.good hy hD σ j (lo+r) t
    have h3 := h t ⟨h0, h1⟩
    change |cdfErr (ball f₁ lo r (y^3) D b l σ) X t -
      cdfErr (ball f₁ lo r (y^3) D b l σ) X (lo+r+pt D l j)| ≤ _
    rw [G.err F]
    set x := lo+r+pt D l j
    set R := rise ((t - x)/l) with hR
    set S := signed rise D l σ (t-(lo+r))
    have hsr : sg (σ j)*R = R := by
      rcases hc with hc | hc | hc
      · rw [hR, rise_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le), mul_zero]
      · rw [hR, rise_of_ge ((le_div_iff₀ hl).mpr (by linarith)), mul_zero]
      · rw [hc]; exact one_mul _
    rw [hsr] at h2
    have e : cdfErr f₁ X t - cdfErr f₁ X x - y^3*b*l^2*S =
        (cdfErr f₁ X t - cdfErr f₁ X x - y^3*b*l^2*R) - b*l^2*(y^3*(S - R)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (b*l^2), abs_mul (y^3), abs_of_pos (show 0 < b*l^2 by positivity),
      abs_of_pos (show 0 < y^3 by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ b*l^2 by positivity)
    have h5 : 0 ≤ b*l^2*(y^2*(|t - x|/l)) := by positivity
    linarith

end OracleCount.NoUniform
