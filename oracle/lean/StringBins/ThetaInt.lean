module

public import EdgePlaces.Share
public import TautString.Basic
public import TautString.HistRisk
import Budget.OrderFinite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Tactic

/-! # The integral of (f'²/f)^(1/3)

It is finite if f has finitely many monotone pieces, whatever its zeros, because then √f has bounded
variation. It is positive if f is not uniform. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringBins
open GeneralPilot SharpRisk EdgePlaces ScoreWeight Budget TautString

variable {f : ℝ → ℝ}

theorem theta_le {x : ℝ} (hx : 0 ≤ f x) :
    theta f x ≤ 2 * (1 + |deriv (fun y => f y^(1/2:ℝ)) x|) := by
  have hr : 0 ≤ 2 * (1 + |deriv (fun y => f y^(1/2:ℝ)) x|) := by positivity
  rcases hx.eq_or_lt with h0 | h0
  · rwa [theta_zero h0.symm]
  by_cases hd : deriv f x = 0
  · rwa [theta, hd, abs_zero, zero_pow two_ne_zero, zero_div, Real.zero_rpow (by norm_num)]
  have h1 := (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.rpow_const (p := 1/2)
    (Or.inl h0.ne')
  rw [h1.deriv]
  set y := |deriv f x * (1/2) * f x^((1/2:ℝ)-1)| with hy'
  have hy : 0 ≤ y := abs_nonneg _
  have h3 : |deriv f x|^2/f x = 4*y^2 := by
    have e : (f x^((1/2:ℝ)-1))^2 = 1/f x := by
      rw [← Real.rpow_mul_natCast hx]; norm_num [Real.rpow_neg_one]
    rw [hy', sq_abs, sq_abs, mul_pow, e]; ring
  rw [theta, h3]
  have h4 : 4*y^2 ≤ (2*(1+y))^3 := by nlinarith [pow_nonneg hy 3, pow_nonneg hy 2]
  refine (Real.rpow_le_rpow (by positivity) h4 (by norm_num)).trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem theta_integrable (h : H1Density f) (hp : PiecewiseMonotone f) :
    Integrable (theta f) unitVol := by
  obtain ⟨m, a, ha, h0, h1, hp⟩ := hp
  have key (j : ℕ) (hj : j ≤ m) :
      BoundedVariationOn (fun x => f x^(1/2:ℝ)) (Icc (a 0) (a j)) := by
    induction j with
    | zero => exact monotone_variation le_rfl (Or.inl (by simp))
    | succ j ih =>
      have hs := ha (Nat.le_succ j)
      have h2 : ∀ x ∈ Icc (a j) (a (j+1)), 0 ≤ f x := fun x hx => h.nonneg x
        ⟨h0 ▸ (ha (Nat.zero_le j)).trans hx.1, h1 ▸ hx.2.trans (ha hj)⟩
      have h3 : BoundedVariationOn (fun x => f x^(1/2:ℝ)) (Icc (a j) (a (j+1))) := by
        refine monotone_variation hs ((hp j hj).imp ?_ ?_)
        · exact fun hm x hx y hy hxy => Real.rpow_le_rpow (h2 x hx) (hm hx hy hxy) (by norm_num)
        · exact fun hm x hx y hy hxy => Real.rpow_le_rpow (h2 y hy) (hm hx hy hxy) (by norm_num)
      have h4 := eVariationOn.Icc_add_Icc (fun x => f x^(1/2:ℝ)) (s := univ)
        (ha (Nat.zero_le j)) hs (mem_univ _)
      simp only [univ_inter] at h4
      rw [BoundedVariationOn, ← h4]
      exact ENNReal.add_ne_top.mpr ⟨ih (Nat.le_of_succ_le hj), h3⟩
  have hv := key m le_rfl
  rw [h0, h1] at hv
  have hd : IntervalIntegrable (deriv fun x => f x^(1/2:ℝ)) volume 0 1 :=
    BoundedVariationOn.intervalIntegrable_deriv (by rwa [uIcc_of_le zero_le_one])
  refine (((intervalIntegrable_const (c := (1:ℝ))).add hd.abs).const_mul 2).1.mono'
    (theta_meas h).aestronglyMeasurable ?_
  filter_upwards [h1_ae h, theta_nonneg h] with x hx hx'
  rw [Real.norm_of_nonneg hx']
  exact theta_le hx.1

theorem roughness_pos (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    0 < TautString.roughness f := by
  refine (roughness_nonneg h).lt_of_ne fun h0 => edgeInt_pos h hne 0 ?_
  have e : edgeW f 0 =ᵐ[unitVol] fun x => (f x * |deriv f x|)^(2/3:ℝ) := by
    filter_upwards [h1_ae h] with x hx
    rw [Real.mul_rpow hx.1 (abs_nonneg _), mul_comm, edgeW]; norm_num
  have hi : Integrable (fun x => (f x * |deriv f x|)^(2/3:ℝ)) unitVol := freeW_int h
  rw [edgeInt, ← ofReal_integral_eq_lintegral_ofReal (hi.congr e.symm) (edgeW_nonneg h 0),
    integral_congr_ae e, ← unit_integral]
  change ENNReal.ofReal (TautString.roughness f) = 0
  rw [← h0, ENNReal.ofReal_zero]

theorem theta_int_pos (h : H1Density f) (hp : PiecewiseMonotone f)
    (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) : 0 < ∫ x in (0:ℝ)..1, theta f x := by
  rw [unit_integral]
  refine (integral_nonneg_of_ae (theta_nonneg h)).lt_of_ne fun h0 => (roughness_pos h hne).ne' ?_
  have h1 := (integral_eq_zero_iff_of_nonneg_ae (theta_nonneg h) (theta_integrable h hp)).1 h0.symm
  rw [TautString.roughness, unit_integral]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1, theta_mul h] with x h2 h3
  rw [← h3, h2]; simp

end OracleCount.StringBins
