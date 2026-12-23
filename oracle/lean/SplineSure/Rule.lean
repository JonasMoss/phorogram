module

public import SplineSure.Close
public import SharpCount.ContentsRules
public import AlmostSure.FinalSpline
public import AlmostSure.OracleLoss
import Mathlib.Tactic

/-! # One rule from the sample, almost surely

The histogram fitted to the cross-validated spline has, along almost every sequence, the sharp loss,
the sharp number of bins and the Borel contents. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SplineSure
open GeneralPilot SharpRisk SharpCount AlmostSure

variable {f : ℝ → ℝ} {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)}
  {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}

theorem root_mul (n : ℕ) (x : ℝ) :
    (n:ℝ)^(1/3:ℝ) * √x = √((n:ℝ)^(2/3:ℝ) * x) := by
  have h : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- For one sequence: a rule fitted to a close spline has the loss of the oracle. -/
theorem FittedRule.loss_lim (hR : FittedRule s B) (h : H1Density f) {ω : ℕ → ℝ} {c : ℝ}
    (hL : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * oracleLoss f (first n ω)) atTop (𝓝 c))
    (hd : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * sqDist (cvSpline n (s n) (first n ω)) f) atTop
      (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * histLoss f (first n ω) (B n (first n ω))) atTop
      (𝓝 c) := by
  have hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(-3:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ rule_tol
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
      (by positivity)
  have hc : 0 ≤ c := ge_of_tendsto' hL fun n => mul_nonneg (by positivity) (oracleLoss_nonneg _ _)
  have h1 := ((hL.sqrt.add (hd.sqrt.const_mul 2)).add hτ.sqrt).pow 2
  simp only [Real.sqrt_zero, mul_zero, add_zero, Real.sq_sqrt hc] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL h1
    (Eventually.of_forall fun n => mul_le_mul_of_nonneg_left
      (oracleLoss_le f _ (hR.free n _)) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h2 := (hR.near n hn (first n ω)).attain (by positivity) (h1_memLp h)
    (hatSum_memLp (2^top n) _)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n:ℝ)^(1/3:ℝ) by positivity)
  rw [mul_add, mul_add, mul_left_comm, root_mul, root_mul, root_mul, root_mul] at h3
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rwa [Real.sq_sqrt (mul_nonneg (by positivity) (histLoss_nonneg _ _ _))] at h4

/-- **One rule for everything, almost surely.** One histogram computed from the sample alone, fitted
to a linear spline chosen by cross-validation, has, for every density in H¹[0,1] and along almost
every sequence of observations: the loss of the oracle to first order, the number of occupied bins
of the oracle, and, if the density is not uniform, the Borel law for the contents of the bins. -/
theorem data_driven_ae : ∃ s B, FittedRule s B ∧ ∀ f : ℝ → ℝ, H1Density f →
    ∀ᵐ ω ∂seqLaw f,
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * histLoss f (first n ω) (B n (first n ω))) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
      Tendsto (fun n : ℕ => (occupied (first n ω) (B n (first n ω)) : ℝ) / (n:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ))) ∧
      ((∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → Tendsto (fun n => ∑' k : ℕ,
        |(sizeCount (first n ω) (B n (first n ω)) (k+1) : ℝ) /
          occupied (first n ω) (B n (first n ω)) - borelMass (k+1)|) atTop (𝓝 0)) := by
  obtain ⟨s, B, hR, -⟩ := exists_fittedRule
  refine ⟨s, B, hR, fun f h => ?_⟩
  have h0 (n : ℕ) (x : ℝ) : 0 ≤ splineErr f (fun n => 2^top n) n x := abs_nonneg _
  have h1 := splineErr_int h fun n => 2^top n
  have h2 := splineErr_lim h top_range
  have hB (ω : ℕ → ℝ) : ∀ᶠ n : ℕ in atTop, PilotNear (cvSpline n (s n) (first n ω)) (first n ω)
      (B n (first n ω)) ((n:ℝ)^(-3:ℝ)) :=
    (eventually_ge_atTop 1).mono fun n hn => hR.near n hn _
  have hcl (ω : ℕ → ℝ) (hd : Tendsto (fun n : ℕ =>
      (n:ℝ)^(2/3:ℝ) * sqDist (cvSpline n (s n) (first n ω)) f) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ =>
        (n:ℝ)^(1/3:ℝ) * √(sqDist (cvSpline n (s n) (first n ω)) f)) atTop (𝓝 0) := by
    have := hd.sqrt
    rw [Real.sqrt_zero] at this
    exact this.congr fun n => (root_mul n _).symm
  have hcon : ∀ᵐ ω ∂seqLaw f, (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → Tendsto (fun n : ℕ =>
        (n:ℝ)^(1/3:ℝ) * √(sqDist (cvSpline n (s n) (first n ω)) f)) atTop (𝓝 0) →
      Tendsto (fun n => ∑' k : ℕ, |(sizeCount (first n ω) (B n (first n ω)) (k+1) : ℝ) /
        occupied (first n ω) (B n (first n ω)) - borelMass (k+1)|) atTop (𝓝 0) := by
    by_cases hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1
    · filter_upwards [cvSpline_ae h hne rule_tol s] with ω h3 _ hd
      exact (h3 hd _ (hB ω)).2
    · exact ae_of_all _ fun ω h3 => absurd h3 hne
  filter_upwards [cvSpline_close_ae h hR.index hR.score, oracle_loss_ae h,
    pilot_count_ae h rule_tol h0 h1 h2, hcon] with ω hd hL hc hb
  refine ⟨FittedRule.loss_lim hR h hL hd, ?_, fun hne => hb hne (hcl ω hd)⟩
  exact hc _ _ (spline_pathClose h top_range (c := fun n i =>
    linPilot (cand n (s n (first n ω))) (first n ω) ((i:ℝ)/(2^top n : ℕ))) (hcl ω hd)) (hB ω)

end OracleCount.SplineSure
