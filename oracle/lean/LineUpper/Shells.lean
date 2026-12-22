module

public import LineUpper.Interval
public import RateLadder.Sobolev
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! An upper bound for the family f(x) = g(log s)/(Z s), s = √(e^{2e}+x²). On the dyadic shell
|x| ∈ [w,2w), log w = e + j log 2, the density varies by a bounded factor and has mass at most
g(log w)/Z, so the shell carries at most C(1+(n g)^{2/3}) bins. Beyond the last shell observations
are counted. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {g g' Ψ : ℝ → ℝ} {C w : ℝ}

namespace TailGen

theorem deriv_abs_le (h : TailGen g Ψ) (hd : ∀ y ≥ Real.exp 1, HasDerivAt g (g' y) y)
    (hC : ∀ y ≥ Real.exp 1, |g' y| ≤ C * g y) (x : ℝ) :
    |_root_.deriv (tailDensity g) x| ≤ (C+1)/smoothAbs x*tailDensity g x := by
  rw [(h.hasDerivAt_density hd x).deriv]
  have hs := smoothAbs_pos x
  have hZ := h.norm_pos
  set y := Real.log (smoothAbs x)
  have hy : y ≥ Real.exp 1 := log_smoothAbs_ge x
  have h1 : |x/smoothAbs x| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]; exact abs_le_smoothAbs x
  have h2 : |g' y - g y| ≤ (C+1)*g y := by
    have := abs_sub (g' y) (g y)
    rw [abs_of_pos (h.pos y hy)] at this
    linarith [hC y hy]
  have h3 := (abs_nonneg _).trans h2
  rw [abs_div, abs_div, abs_mul, abs_of_pos hZ, abs_of_pos (pow_pos hs 2)]
  calc |g' y - g y| * |x/smoothAbs x| / smoothAbs x^2 / (∫ t, rawTail g t) ≤
        ((C+1)*g y)*1/smoothAbs x^2/(∫ t, rawTail g t) := by gcongr
    _ = _ := by unfold tailDensity rawTail; field_simp; rfl

theorem density_le (h : TailGen g Ψ) (hw : Real.exp (Real.exp 1) ≤ w) {x : ℝ} (hx : w ≤ |x|) :
    tailDensity g x ≤ g (Real.log w)/(∫ t, rawTail g t)/w := by
  have hw0 : 0 < w := (Real.exp_pos _).trans_le hw
  have hlog : Real.exp 1 ≤ Real.log w := (Real.le_log_iff_exp_le hw0).mpr hw
  have hs : w ≤ smoothAbs x := hx.trans (abs_le_smoothAbs x)
  have hZ := h.norm_pos
  change g (Real.log (smoothAbs x))/smoothAbs x/_ ≤ _
  rw [div_right_comm]
  have h1 := h.anti hlog (log_smoothAbs_ge x) (Real.log_le_log hw0 hs)
  have h2 := (h.pos _ hlog).le
  gcongr

theorem tail_upper (h : TailGen g Ψ) (hw : Real.exp (Real.exp 1) ≤ w) :
    (∫ t in Ioi w, tailDensity g t) ≤ 2*Ψ (Real.log w)/(∫ t, rawTail g t) := by
  have hw0 : 0 < w := (Real.exp_pos _).trans_le hw
  have hlog : Real.exp 1 ≤ Real.log w := (Real.le_log_iff_exp_le hw0).mpr hw
  unfold tailDensity
  rw [integral_div]
  refine div_le_div_of_nonneg_right ?_ h.norm_pos.le
  have h1 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := w) (fun x _ => h.primitive x) (fun t ht =>
    mul_nonneg (h.raw_pos t).le (div_nonneg (hw0.le.trans (le_of_lt ht)) (smoothAbs_pos t).le))
    h.primitive_lim
  rw [zero_sub, neg_neg] at h1
  calc (∫ t in Ioi w, rawTail g t) ≤ ∫ t in Ioi w, 2*(rawTail g t*(t/smoothAbs t)) := by
        refine setIntegral_mono_on h.raw_integrable.integrableOn
          ((h.weighted_integrable hw0.le).const_mul 2) measurableSet_Ioi fun t ht => ?_
        have ht : w < t := ht
        have h2 : 1 ≤ 2*(t/smoothAbs t) := by
          rw [← mul_div_assoc, le_div_iff₀ (smoothAbs_pos t), one_mul]
          refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
          have : Real.exp (Real.exp 1)^2 ≤ t^2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
          nlinarith
        have := mul_le_mul_of_nonneg_left h2 (h.raw_pos t).le
        linarith
    _ = 2*Ψ (Real.log (smoothAbs w)) := by rw [integral_const_mul, h1]
    _ ≤ _ := by
      have := h.psi_anti hlog (log_smoothAbs_ge w)
        (Real.log_le_log hw0 ((le_abs_self w).trans (abs_le_smoothAbs w)))
      linarith

/-- **Upper bound for the family**, for every number J of shells. -/
theorem upper (h : TailGen g Ψ) (hd : ∀ y ≥ Real.exp 1, HasDerivAt g (g' y) y)
    (hc : ContinuousOn g' (Ici (Real.exp 1))) (hC : ∀ y ≥ Real.exp 1, |g' y| ≤ C * g y) :
    ∃ D : ℝ, 0 < D ∧ ∀ n J : ℕ, CountBound (tailDensity g) n univ
      (D*((1+(n:ℝ)^(2/3:ℝ)) +
        ∑ j ∈ Finset.range J, (1+(n*g (Real.exp 1+j*Real.log 2))^(2/3:ℝ)) +
        n*Ψ (Real.exp 1+J*Real.log 2))) := by
  obtain ⟨C₀, hC₀, hint⟩ := interval_upper
  have hf := h.density
  have hZ := h.norm_pos
  set f := tailDensity g
  set Z := ∫ t, rawTail g t
  set A := Real.exp (Real.exp 1)
  have hA : 0 < A := Real.exp_pos _
  have hCn : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC _ le_rfl)
    exact nonneg_of_mul_nonneg_left h1 (h.pos _ le_rfl)
  have hpos (x) : 0 < f x := h.pos_density x
  have hsm := (h.classicalH1 hd hc hC).smooth
  have hdiff (x) : DifferentiableAt ℝ f x := (hsm.differentiable one_ne_zero) x
  let K (L : ℝ) := C₀*(1+L^2*Real.exp L^2)
  have hK (L : ℝ) : 0 < K L := by positivity
  let z := (1/Z)^(2/3:ℝ)
  have hz : 0 ≤ z := by positivity
  -- one shell
  have shell (n : ℕ) {u w : ℝ} (hw : A ≤ w) (hu : ∀ x ∈ Icc u (u+w), w ≤ |x|) :
      CountBound f n (Ico u (u+w)) (K (C+1)*(1+z)*(1+(n*g (Real.log w))^(2/3:ℝ))) := by
    have hw0 : 0 < w := hA.trans_le hw
    have hlog : Real.exp 1 ≤ Real.log w := (Real.le_log_iff_exp_le hw0).mpr hw
    have hg := (h.pos _ hlog).le
    have h1 := hint f u w (C+1) hf hw0 (by linarith) (fun x _ => hpos x) (fun x _ => hdiff x)
      (fun x hx => (h.deriv_abs_le hd hC x).trans (by
        have h2 := (hu x hx).trans (abs_le_smoothAbs x)
        have h3 := (hpos x).le
        have h4 : (C+1)/smoothAbs x ≤ (C+1)/w := by gcongr
        exact mul_le_mul_of_nonneg_right h4 h3)) n
    refine h1.mono subset_rfl ?_
    have hq : (∫ x in u..u+w, f x) ≤ g (Real.log w)/Z := by
      have h2 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : u ≤ u+w)
        hf.integrable.intervalIntegrable (intervalIntegrable_const (c := g (Real.log w)/Z/w))
        fun x hx => h.density_le hw (hu x hx)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      refine h2.trans_eq ?_
      field_simp; ring
    have hq0 : 0 ≤ ∫ x in u..u+w, f x :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) hf.nonneg
    have h3 : (n*∫ x in u..u+w, f x)^(2/3:ℝ) ≤ (n*g (Real.log w))^(2/3:ℝ)*z := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      calc _ ≤ n*(g (Real.log w)/Z) := by gcongr
        _ = _ := by ring
    have h4 : 0 ≤ (n*g (Real.log w))^(2/3:ℝ) := by positivity
    change K (C+1)*_ ≤ _
    rw [mul_assoc (K (C+1)) (1+z)]
    refine mul_le_mul_of_nonneg_left ?_ (hK (C+1)).le
    nlinarith
  -- the center
  have center (n : ℕ) : CountBound f n (Ico (-A) A) (K (2*(C+1))*(1+(n:ℝ)^(2/3:ℝ))) := by
    have h1 := hint f (-A) (2*A) (2*(C+1)) hf (by linarith) (by linarith) (fun x _ => hpos x)
      (fun x _ => hdiff x) (fun x hx => (h.deriv_abs_le hd hC x).trans (by
        have h3 := (hpos x).le
        have h2 : A ≤ smoothAbs x := smoothAbs_ge x
        have h4 : (C+1)/smoothAbs x ≤ (C+1)/A := by gcongr
        have h5 : 2*(C+1)/(2*A) = (C+1)/A := by field_simp
        rw [h5]
        exact mul_le_mul_of_nonneg_right h4 h3)) n
    rw [show -A+2*A = A by ring] at h1
    refine h1.mono subset_rfl (mul_le_mul_of_nonneg_left ?_ (hK _).le)
    have hq : (∫ x in -A..A, f x) ≤ 1 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← hf.total]
      exact setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
    have hq0 : 0 ≤ ∫ x in -A..A, f x :=
      intervalIntegral.integral_nonneg_of_forall (by linarith) hf.nonneg
    have : (n*∫ x in -A..A, f x)^(2/3:ℝ) ≤ (n:ℝ)^(2/3:ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      exact mul_le_of_le_one_right (Nat.cast_nonneg n) hq
    linarith
  let W (j : ℕ) := A*2^j
  have hWs (j) : W (j+1) = W j+W j := by unfold W; ring
  have hWA (j) : A ≤ W j := le_mul_of_one_le_right hA.le (one_le_pow₀ (by norm_num))
  have hlogW (j : ℕ) : Real.log (W j) = Real.exp 1+j*Real.log 2 := by
    unfold W; rw [Real.log_mul hA.ne' (by positivity), Real.log_exp, Real.log_pow]
  let D₁ := K (2*(C+1))
  let D₂ := 2*(K (C+1)*(1+z))
  have inner (n J : ℕ) : CountBound f n (Ico (-W J) (W J)) (D₁*(1+(n:ℝ)^(2/3:ℝ)) +
      D₂*∑ j ∈ Finset.range J, (1+(n*g (Real.exp 1+j*Real.log 2))^(2/3:ℝ))) := by
    induction J with
    | zero => simpa [W] using center n
    | succ J ih =>
      have hw := hWA J
      have hw0 : 0 < W J := hA.trans_le hw
      have h1 := shell n (u := W J) hw fun x hx => hx.1.trans (le_abs_self x)
      have h2 := shell n (u := -(2*W J)) hw fun x hx => by
        rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
      have h3 := (ih.union h1).union h2
      rw [hlogW] at h3
      refine h3.mono ?_ (le_of_eq ?_)
      · intro x hx
        rw [hWs] at hx
        rcases lt_or_ge x (-W J) with h4 | h4
        · exact .inr ⟨by linarith [hx.1], by linarith⟩
        rcases lt_or_ge x (W J) with h5 | h5
        · exact .inl (.inl ⟨h4, h5⟩)
        · exact .inl (.inr ⟨h5, by linarith [hx.2]⟩)
      · rw [Finset.sum_range_succ]; ring
  refine ⟨D₁+D₂+4/Z, by have := hK (2*(C+1)); have := hK (C+1); positivity, fun n J => ?_⟩
  have hw := hWA J
  have hw0 : 0 < W J := hA.trans_le hw
  have hΨ := h.tail_upper hw
  rw [hlogW] at hΨ
  have r1 := (CountBound.tally hf n (measurableSet_Ici (a := W J)))
  have r2 := (CountBound.tally hf n (measurableSet_Iic (a := -W J)))
  have e1 : (∫ x in Ici (W J), f x) = ∫ x in Ioi (W J), f x := integral_Ici_eq_integral_Ioi
  have e2 : (∫ x in Iic (-W J), f x) = ∫ x in Ioi (W J), f x := by
    rw [← integral_comp_neg_Ioi]
    exact integral_congr_ae (ae_of_all _ fun x => tailDensity_even g x)
  rw [e1] at r1
  rw [e2] at r2
  refine (((inner n J).union r1).union r2).mono ?_ ?_
  · intro x _
    rcases le_or_gt x (-W J) with h4 | h4
    · exact .inr h4
    rcases lt_or_ge x (W J) with h5 | h5
    · exact .inl (.inl ⟨h4.le, h5⟩)
    · exact .inl (.inr h5)
  · set s := ∑ j ∈ Finset.range J, (1+(n*g (Real.exp 1+j*Real.log 2))^(2/3:ℝ))
    have hs : 0 ≤ s := Finset.sum_nonneg fun j _ => by
      have hj : Real.exp 1 ≤ Real.exp 1+j*Real.log 2 :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (Real.log_nonneg (by norm_num)))
      have := (h.pos _ hj).le
      positivity
    have h0 : 0 ≤ Ψ (Real.exp 1+J*Real.log 2) := by
      have h1 : 0 ≤ ∫ x in Ioi (W J), f x := setIntegral_nonneg measurableSet_Ioi fun x _ => hf.nonneg x
      have h2 := h1.trans hΨ
      rw [le_div_iff₀ hZ, zero_mul] at h2; linarith
    set y := Ψ (Real.exp 1+J*Real.log 2)
    have h1 : n*(∫ x in Ioi (W J), f x) ≤ 2/Z*(n*y) := by
      calc _ ≤ n*(2*y/Z) := by gcongr
        _ = _ := by ring
    have h2 : 0 ≤ (n:ℝ)*y := by positivity
    have h3 : 0 ≤ 1+(n:ℝ)^(2/3:ℝ) := by positivity
    have hD1 : 0 < D₁ := hK _
    have hD2 : 0 < D₂ := by have := hK (C+1); positivity
    have hZ' : 0 < 1/Z := by positivity
    have e3 : (D₁+D₂+4/Z)*((1+(n:ℝ)^(2/3:ℝ))+s+n*y) = D₁*(1+(n:ℝ)^(2/3:ℝ)) + D₂*s + 2*(2/Z*(n*y)) +
        (D₁*(s+n*y) + D₂*((1+(n:ℝ)^(2/3:ℝ))+n*y) + 4*(1/Z)*((1+(n:ℝ)^(2/3:ℝ))+s)) := by ring
    rw [e3]
    have h4 : 0 ≤ D₁*(s+n*y) + D₂*((1+(n:ℝ)^(2/3:ℝ))+n*y) + 4*(1/Z)*((1+(n:ℝ)^(2/3:ℝ))+s) := by positivity
    linarith

end TailGen

end OracleCount
