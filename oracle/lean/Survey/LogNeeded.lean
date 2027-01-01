import Survey.RoughRate
import LogNeeded.Main

/-! # The logarithm is needed for p = 2/3

`Survey.flat_rule` has the rate (log n / n)^(2/3), uniformly over the densities with V_(2/3)(f²) ≤ W. No estimator has a
better one in the worst case, also if f is bounded. So this is the minimax rate for p = 2/3. This is the remark after
Theorem 10 of oracle/entries/roughness.md. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey
open OracleCount

theorem roughness_le {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 1)) {v : ℝ}
    (h : ∀ S, RoughRisk.Family S → RoughRisk.rough g S ≤ v) :
    FiniteRoughness (2/3) g ∧ roughness (2/3) g ≤ v := by
  have h1 (S) (hS : Disjoint01 S) : roughSum (2/3) g S ≤ v := by
    rw [roughSum_eq hg hS]; exact h S ⟨hS.inside, hS.disjoint⟩
  have : Nonempty {S // Disjoint01 S} := ⟨⟨∅, by simp, by simp⟩⟩
  exact ⟨⟨v, h1⟩, ciSup_le fun S => h1 S.1 S.2⟩

/-- **The logarithm is needed.** Let M > 1 and v > 0. There is c > 0 such that for all large n every estimator has a
density f on [0,1] with f ≤ M, V_(2/3)(f²) ≤ v and V_(2/3)(f) ≤ v at which its mean loss is at least
c (log n / n)^(2/3). An estimator is any measurable function of the sample and the place. -/
theorem log_needed {M v : ℝ} (hM : 1 < M) (hv : 0 < v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Sample n → ℝ → ℝ, Measurable (Function.uncurry h) →
      ∃ f, RoughOf (2/3) f ∧ (∀ x, f x ≤ M) ∧ (roughness (2/3) fun x => f x ^ 2) ≤ v ∧
        FiniteRoughness (2/3) f ∧ roughness (2/3) f ≤ v ∧
        ENNReal.ofReal (c * (Real.log n / n)^(2/3:ℝ)) ≤
          ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((h X x - f x)^2)) ∂samples f n := by
  obtain ⟨c, hc, H⟩ := LogNeeded.log_lower hM hv
  refine ⟨c, hc, H.mono fun n H h hh => ?_⟩
  obtain ⟨f, hm, hb, h1, h2, h3, h4⟩ := H h hh
  have h0 (x) : 0 ≤ f x := by linarith [(hb x).1]
  have hi (k : ℕ) : IntegrableOn (fun x => f x ^ k) (Ioc 0 1) :=
    (integrable_const (M^k)).mono' (hm.pow_const k).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (h0 x) k)]; exact pow_le_pow_left₀ (h0 x) (hb x).2 k)
  obtain ⟨a1, a2⟩ := roughness_le (by simpa using hi 1) h2
  obtain ⟨b1, b2⟩ := roughness_le (hi 2) h3
  refine ⟨f, ⟨hm, h0, h1, hi 4, b1⟩, fun x => (hb x).2, b2, a1, a2, ?_⟩
  simp only [samples_eq, unit_eq]
  exact h4

end Survey
