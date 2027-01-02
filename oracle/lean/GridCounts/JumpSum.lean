module
public import GridCounts.JumpSumBound
public import GridCounts.JumpBlockLaw
import Mathlib.Tactic

/-! # Concentration of the sum on disjoint blocks

For oracle/notes/ratio-one-general.md §1, hypothesis (J), apply the
independent sum estimate to the translated subintervals of one path.
-/

open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem jumpBlock_integrable {k : ℕ} {u : ℝ} (hk : 0 < k) (hu : 0 < u) (i : ℕ) (β : ℝ) :
    Integrable (jumpBlock k i u β) lineLaw :=
  (jumpBlock_law hk hu i β).symm.integrable_snd (integrable_lineBins hk hu β)

theorem jump_sum :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 → ∀ m k : ℕ, 0 < m → 0 < k →
      1 ≤ (k:ℝ)*u →
      (∫ p, |(∑ i ∈ Finset.range m, jumpBlock k i u β p) -
        (m:ℝ)*(∫ q, (lineBins k u β q:ℝ) ∂lineLaw)| ∂lineLaw) ≤
          C * √(m:ℝ) * ((k:ℝ)*u) * (1/u)^((1:ℝ)/5) := by
  obtain ⟨C,hC,hb⟩ := jump_sum_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with u hb hu β hβ m k _ hk hku
  change 0 < u at hu
  exact hb β hβ m k hk hku _ (jumpBlock_indep hk hu β) (fun i => jumpBlock_law hk hu i β)

end OracleCount.GridCone
