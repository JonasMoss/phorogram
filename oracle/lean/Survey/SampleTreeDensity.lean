import SampleTree.Density.Upper
import SampleTree.Density.Heights
import SampleTree.Density.Ball

/-! # The sample and the tree, for densities

We observe n independent points from a density f on [0,1] with f ≤ M. The loss is ∫ (est - f)². The class conditions,
the risk and the two costs of a tree are defined in `SampleTree.Density.Defs`. `Survey.sample_tree` is the theorem for
white noise. -/

open scoped ENNReal
noncomputable section
namespace Survey
open SampleTree

variable {n : ℕ} {M : ℝ} {Θ : Set (ℝ → ℝ)}

/-- **The minimax risk is at most 2400 M times the worst cost of the best tree.** This holds for every set of densities
f ≤ M. The cost of a tree T at f is ∑_{I ∉ T} b_I² + |T| / n, where b_I are the Haar coefficients of f. -/
theorem sample_tree_density_upper (hn : 1 ≤ n) (hM : ∀ f ∈ Θ, DensityLE M f) :
    sampleMinimax n Θ ≤ ENNReal.ofReal (2400 * M) * ⨆ f ∈ Θ, flatCost n f :=
  upper_density hn hM

/-- **The worst cost of the best tree is at most 110000 M² times the minimax risk.** Here Θ must have two things with each
f: every density between 1/2 and 3/2 whose Haar coefficients are at most those of f in size, and every result of
exchanging the halves of a dyadic interval. -/
theorem sample_tree_density_lower (hn : 1 ≤ n) (hΘ : ClosedClass Θ) (hM : ∀ f ∈ Θ, DensityLE M f) :
    ⨆ f ∈ Θ, flatCost n f ≤ ENNReal.ofReal (110000 * M^2) * sampleMinimax n Θ := by
  refine iSup₂_le fun f hf => ?_
  have h := (hM f hf).one_le
  simp only [sampleMinimax, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (by positivity : 0 < 110000 * M^2)).ne'
    ENNReal.ofReal_ne_top]
  exact le_iInf₂ fun est hest => lower_density hn hΘ hM hf hest

/-- The same two bounds if each node I costs the mean of f over I, divided by n. -/
theorem sample_tree_density_height (hn : 1 ≤ n) (hΘ : ClosedClass Θ) (hM : ∀ f ∈ Θ, DensityLE M f) :
    ⨆ f ∈ Θ, heightCost n f ≤ ENNReal.ofReal (110000 * M^3) * sampleMinimax n Θ ∧
      sampleMinimax n Θ ≤ ENNReal.ofReal (9600 * M^3) * ⨆ f ∈ Θ, heightCost n f := by
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨by simp, (sample_tree_density_upper hn hM).trans (by simp)⟩
  have h0 : 0 ≤ M := by linarith [(hM f₀ hf₀).one_le]
  obtain ⟨h1, h2⟩ := flat_height (n := n) hΘ.shrink hM
  constructor
  · refine (h1.trans (mul_le_mul_right (sample_tree_density_lower hn hΘ hM) _)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul h0]; congr 2; ring
  · refine ((sample_tree_density_upper hn hM).trans (mul_le_mul_right h2 _)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring

/-- The theorem for the densities f ≤ M with V_p(f) ≤ v, with dyadic intervals only. The constants do not depend on p, v
or n. -/
theorem sample_tree_density_ball {p : ℝ} (hn : 1 ≤ n) (hM : 3/2 ≤ M) (hp : 0 ≤ p) (v : ℝ) :
    ⨆ f ∈ densityBall M p v, flatCost n f ≤ ENNReal.ofReal (110000 * M^2) * sampleMinimax n (densityBall M p v) ∧
      sampleMinimax n (densityBall M p v) ≤ ENNReal.ofReal (2400 * M) * ⨆ f ∈ densityBall M p v, flatCost n f :=
  ⟨sample_tree_density_lower hn (closed_densityBall hM hp) fun _ h => h.1, sample_tree_density_upper hn fun _ h => h.1⟩

end Survey
