module
public import GridCounts.StableSlideHit
public import GridCounts.StableCellBudget
import Mathlib.Tactic

/-! # Mean number of intervals forced by endpoint slides

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Every exact optimizer visits all the forced intervals, for any
nonnegative tolerance. Integrate their indicators using the uniform
bound on the number of occupied cells.
-/

open Finset Real MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem stable_slide_hit {R : ℝ} (hR : 1 ≤ R) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ γ : ℝ, 0 ≤ γ → ∀ I : Finset ℕ,
        ∑ i ∈ I, lineLaw.real {w | slideHit (latticeSites 0 u) (u*k) (i*D) (i*D+D) γ w} ≤
          K/√D := by
  obtain ⟨K,hK,h⟩ := stable_cell_mean hR
  refine ⟨K,hK,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr D hD hD' γ hγ I
  change 0 < u at hu
  obtain ⟨V,hi,he,ha⟩ := h k hk hl hr D hD (by linarith only [hR,hD'])
  have hf := sampleSites_finite 0 0 (u*k) hu
  let E (i : ℕ) := {w | slideHit (latticeSites 0 u) (u*k) (i*D) (i*D+D) γ w}
  let f (i : ℕ) := (E i).indicator fun _ => (1:ℝ)
  have hm (i : ℕ) : MeasurableSet (E i) := measurableSet_slideHit hf _ _ _
  have hj (i) (_ : i ∈ I) : Integrable (f i) lineLaw := (integrable_const _).indicator (hm i)
  have hp : ∀ᵐ w ∂lineLaw, ∑ i ∈ I, f i w ≤ V w := by
    filter_upwards [ha] with w hw
    obtain ⟨x,h₀,h₁,hx⟩ := lineBins_attained hk hu 0 w
    rw [show linePrice u 0 = 0 by simp [linePrice]] at hx
    have hroute := hx.route h₀ h₁
    simp only [f,E,Set.indicator,sum_boole]
    exact (Nat.cast_le.mpr (slideHit_card (hroute.turnNear_of_best hf hx hγ) hD I)).trans
      (hw.2 (hroute.turnNear_of_best hf hx (by norm_num)))
  have hb := integral_mono_ae (integrable_finsetSum _ hj) hi hp
  rw [integral_finsetSum _ hj] at hb
  exact (sum_congr rfl fun i _ =>
    (integral_indicator_one (μ := lineLaw) (hm i)).symm).trans_le (hb.trans he)

end OracleCount.GridCone
