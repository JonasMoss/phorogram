module
public import GridCounts.StableReturnAnchor
import Mathlib.Tactic

/-! # Large shared turns between separated returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the height and margin coefficients before choosing the turn
scale. The allowed interior excess grows linearly in that scale,
while the number of exceptional sites decays as its inverse square root.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_returns {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ g > (0:ℝ), ∃ B₀ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∀ B : ℝ, B₀ ≤ B → B ≤ t^2 →
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
            ∃ U : Finset ℝ, (U.card:ℝ) ≤ ε*t/√B ∧
              returnControl (latticeSites 0 u) 0 (u*k) (B/t^2) (1/(B*t^2))
                (A/t^4) (s/t^2) (g*B/t^6) (linePath p) U := by
  obtain ⟨g,hg,h⟩ := stable_wide_outside hR hε hq
  refine ⟨g/2,half_pos hg,8*A^2/(g*s),by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr
  change 0 < u at hu
  intro t B hB hB'
  have ht : 0 < t := by unfold t; positivity
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  have h₁ : B/t^2 ≤ 1 := (div_le_one (by positivity)).mpr hB'
  have h₂ : B/t^2*(1/(B*t^2)) ≤ 1/t^4 := le_of_eq (by field_simp)
  obtain ⟨E,hE,he⟩ := h k hk hl hr _ (by positivity) h₁ _ (by positivity) h₂
  refine ⟨E,hE,fun p hp => ?_⟩
  obtain ⟨U,hU,ha⟩ := he p hp
  refine ⟨U,hU.trans_eq ?_,ha.returns (sampleSites_finite _ _ _ hu) (by positivity)
    (by positivity) ?_⟩
  · rw [sqrt_div hb.le,sqrt_sq ht.le,div_div_eq_mul_div]
  · have hh := (div_le_iff₀ (by positivity)).mp hB
    field_simp
    linarith only [hh]

end OracleCount.GridCone
