module
public import Penalised.ClockDrift
import Mathlib.Tactic

/-! A uniform bound for the sum of weighted squared slopes. Only one
power of the density is needed to cancel the slope denominator. -/
open MeasureTheory Filter Topology Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

private theorem deriv_average_sq {f : ℝ → ℝ} (hf : H1Density f) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    (r-l) * cellAverage (deriv f) l r ^ 2 ≤ ∫ t in l..r, deriv f t ^ 2 := by
  have hs : uIcc l r ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hlr.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hl hr
  have hc := integral_cauchy hlr (hf.ac.intervalIntegrable_deriv.mono_set hs)
    (hf.sq.mono_set hs)
  rw [cellAverage,div_pow,← mul_div_assoc,sq (r-l),mul_div_mul_left _
    _ (sub_pos.mpr hlr).ne',div_le_iff₀ (sub_pos.mpr hlr), mul_comm _ (r-l)]
  exact hc

private theorem slope_cancel {f : ℝ → ℝ} {x w : ℝ} (n J : ℕ) (hx : 0 ≤ f x) (hw : 0 < w) :
    f x ^ 2 * (blockSlope f n x w J)^2 =
      f x * (n*w^3) * cellAverage (deriv f) x (x+w*J)^2 := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]; simp
  rw [blockSlope,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem slope_sum_bound {f : ℝ → ℝ} {c : ℝ} {J : ℕ} {w : ℕ → ℝ}
    (hf : H1Density f) (hc : 0 < c) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ (k : ℕ) (x : Fin k → ℝ),
      (∀ i, 0 ≤ x i) → (∀ i, x i+w n*J ≤ 1) →
      (∀ i j, i<j → x i+w n*J ≤ x j) →
      w n * (∑ i, f (x i)^2 * (1+(blockSlope f n (x i) (w n) J)^2)) ≤ K := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  let M := max 1 A
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he : 0 ≤ ∫ t in (0:ℝ)..1, deriv f t ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
  refine ⟨M^2 + M*(2*c)^3*(∫ t in (0:ℝ)..1, deriv f t ^ 2),by positivity,?_⟩
  filter_upwards [width_window hc zero_lt_one hw,hw.eventually_lt_const
    (by linarith : c < 2*c)] with n hn hn' k x hl hr ho
  have hp := hn.2.1
  have hnw : (n:ℝ)*(w n)^3 ≤ (2*c)^3 := by
    have h := pow_le_pow_left₀ (by positivity) hn'.le 3
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity)] at h
    norm_num at h
    exact h
  have hd : DisjointIntervals 0 1 x (fun i => x i+w n*J) := by
    refine ⟨hl,fun i => lt_add_of_pos_right _ (by positivity),hr,?_⟩
    intro i j hij
    exact (lt_or_gt_of_ne hij).imp (ho i j) (ho j i)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, (w n*M^2 + M*(2*c)^3*(∫ t in x i..(x i+w n*J), deriv f t ^ 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hx : x i ∈ Icc (0:ℝ) 1 := ⟨hl i,(hd.lt i).le.trans (hr i)⟩
      have hx₀ := hf.nonneg _ hx
      have hxM : f (x i) ≤ M := by
        have h := hA _ hx
        rw [ext_eq hx,Real.norm_of_nonneg hx₀] at h
        exact h.trans (le_max_right _ _)
      have ha : w n * cellAverage (deriv f) (x i) (x i+w n*J)^2 ≤
          ∫ t in x i..(x i+w n*J), deriv f t ^ 2 := by
        refine le_trans ?_ (deriv_average_sq hf (hl i) (hd.lt i) (hr i))
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.le
          (by exact_mod_cast hJ : (1:ℝ) ≤ J)) (sq_nonneg _)
      rw [mul_add,mul_one,mul_add,slope_cancel n J hx₀ hp,mul_left_comm (w n) (_ * _)]
      gcongr
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
        Fintype.card_fin, ← Finset.mul_sum, ← mul_assoc, mul_comm (k:ℝ)]
      exact add_le_add (mul_le_of_le_one_left (sq_nonneg _)
        (block_count hJ hp hl hr ho)) (mul_le_mul_of_nonneg_left
          (hd.sum_integral_le zero_le_one hf.sq (fun _ => sq_nonneg _)) (by positivity))

end OracleCount.Penalised.Local
