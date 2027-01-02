module
public import Penalised.Rate
import Mathlib.Tactic

/-! A deterministic envelope for the tilted empirical optimum at fixed sample size. -/
open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

private theorem ise_upper {g : ℝ → ℝ} (hg : Continuous g) {n : ℕ} (X : Fin n → ℝ)
    {B : Bins} (h : FreePartition B) :
    ise g X B ≤ 2 * (∫ x in (0:ℝ)..1, g x ^ 2) + 2 * energy X B := by
  unfold ise energy
  rw [← sum_integral_eq h (f := fun x => g x ^ 2) (by apply Continuous.intervalIntegrable; fun_prop),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  let u := sampleHeight X e.1 e.2
  calc
    _ ≤ ∫ x in e.1..e.2, 2 * g x ^ 2 + 2 * u ^ 2 := by
      apply intervalIntegral.integral_mono_on (h.proper _ he).2.1.le
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro x _
      change (g x - u)^2 ≤ _
      nlinarith [sq_nonneg (g x + u)]
    _ = _ := by
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
      unfold u
      ring

theorem empirical_bound {f : ℝ → ℝ} (hf : H1Density f) (n : ℕ) {w : ℝ} (hw : 0 < w)
    (p q : ℝ) : ∃ K : ℝ, ∀ X : Fin n → ℝ, ∀ B : Bins, Valid w B →
      |-lsScore X p B + q * (n * histLoss f X B)| ≤ K := by
  let I := ∫ x in (0:ℝ)..1, ext f x ^ 2
  refine ⟨n * (1/w) + |p| * (1/w) + |q| * (2 * n * I + 2 * (n * (1/w))), ?_⟩
  intro X B h
  have hu : n * energy X B ≤ n * (1/w) := by
    simpa only [lsScore, zero_mul, sub_zero] using lsScore_bound hw le_rfl X h
  have he : 0 ≤ energy X B :=
    Finset.sum_nonneg fun e he => mul_nonneg (hw.le.trans (h.2 e he)) (sq_nonneg _)
  have hl : n * histLoss f X B ≤ 2 * n * I + 2 * (n * (1/w)) := by
    rw [histLoss_ext, h.1.histLoss_cont X hf.dens.cont]
    change n * ise (ext f) X B ≤ _
    have hi : ise (ext f) X B ≤ 2 * I + 2 * energy X B := ise_upper hf.dens.cont X h.1
    linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) n)]
  apply (abs_add_le _ _).trans
  rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n)
    (histLoss_nonneg f X B))]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
  apply (abs_sub _ _).trans
  obtain ⟨h₁,h₂⟩ := weight_bounds h hw X
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) he), abs_mul, abs_of_nonneg h₁]
  exact add_le_add hu (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

end OracleCount.Penalised
