import RandomCuts.Starting
import Information.Positive

/-! # Check: random candidates for samples, with the density 1/2 + x

The density meets the hypotheses, and its limit is positive for every number of candidates. -/

open MeasureTheory Set Filter
open scoped Topology
open OracleCount OracleCount.RandomCuts

example {M : ℕ} (hM : 1 ≤ M) : ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧ ∀ k : ℕ → ℕ, (∀ n, 0 < k n) →
    Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)/k n) atTop atTop → (∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/k n ≤ a n) →
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * startRisk M density n (k n)) atTop
      (𝓝 (greedyConst M hM * ∫ x in (0:ℝ)..1, (density x*|deriv density x|)^(2/3:ℝ))) :=
  random_cuts_samples density_h1 hM

example {M : ℕ} (hM : 1 ≤ M) :
    0 < greedyConst M hM * ∫ x in (0:ℝ)..1, (density x*|deriv density x|)^(2/3:ℝ) :=
  mul_pos (lt_trans (by norm_num) (greedyConst_spec hM).1)
    (Information.J_pos density_h1 ⟨0, by simp, by norm_num [density]⟩)

#check @random_cuts_samples
#check @random_cuts_uniform
#print axioms random_cuts_samples
#print axioms random_cuts_uniform
