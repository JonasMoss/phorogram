module
public import GridCounts.StableReturnAnchor
import Mathlib.Tactic

/-! # Large shared turns between separated returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The allowed excess grows linearly in the turn scale and in the
fraction of exceptional sites. This also gives a threshold on the
turn scale for each choice of return height and margin.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_returns_rate {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∀ B : ℝ, 0 < B → B ≤ t^2 →
          ∀ A s : ℝ, 0 < A → 0 < s → A^2 ≤ c*ε*s*B →
          ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
            ∃ U : Finset ℝ, (U.card:ℝ) ≤ ε*t/√B ∧
              returnControl (latticeSites 0 u) 0 (u*k) (B/t^2) (1/(B*t^2))
                (A/t^4) (s/t^2) (4*c*ε*B/t^6) (linePath p) U := by
  obtain ⟨g,hg,h⟩ := stable_wide_rate hR hq
  refine ⟨g/8,by positivity,fun {ε} hε he => ?_⟩
  filter_upwards [h hε he,self_mem_nhdsWithin] with u h hu k hk hl hr
  change 0 < u at hu
  intro t B hb hB' A s _ hs hA
  have ht : 0 < t := by unfold t; positivity
  have h₁ : B/t^2 ≤ 1 := (div_le_one (by positivity)).mpr hB'
  have h₂ : B/t^2*(1/(B*t^2)) ≤ 1/t^4 := le_of_eq (by field_simp)
  obtain ⟨E,hE,he⟩ := h k hk hl hr _ (by positivity) h₁ _ (by positivity) h₂
  refine ⟨E,hE,fun p hp => ?_⟩
  obtain ⟨U,hU,ha⟩ := he p hp
  refine ⟨U,hU.trans_eq ?_,ha.returns (sampleSites_finite _ _ _ hu) (by positivity)
    (by positivity) ?_⟩
  · rw [sqrt_div hb.le,sqrt_sq ht.le,div_div_eq_mul_div]
  · field_simp
    linarith only [hA]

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
  obtain ⟨c,hc,h⟩ := stable_returns_rate hR hq
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  refine ⟨4*c*e,by positivity,A^2/(c*e*s),by positivity,?_⟩
  filter_upwards [h he (min_le_right _ _),self_mem_nhdsWithin] with u h hu k hk hl hr t B hB hB'
  change 0 < u at hu
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  obtain ⟨E,hE,ha⟩ := h k hk hl hr B hb hB' A s hA hs ((div_le_iff₀' (by positivity)).mp hB)
  refine ⟨E,hE,fun p hp => ?_⟩
  obtain ⟨U,hU,hw⟩ := ha p hp
  have ht : 0 ≤ t := by unfold t; positivity
  exact ⟨U,hU.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) ht) (sqrt_nonneg _)),hw⟩

end OracleCount.GridCone
