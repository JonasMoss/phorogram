module
public import GridCounts.StableTollMaximal
import Mathlib.Tactic

/-! # Uniformly few starts inside intervals of high local saving

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The normalized number of starts decays faster than the reciprocal of
the threshold. Both price signs and all large thresholds share one event.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_toll_maximal {ε q R : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ A₀ > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ β : ℝ, 0 < |β| → |β| ≤ a → ∀ A ≥ A₀,
          let v := linePrice u β
          A*((tollMaximal S (linePath p) x j v (A*|v|)).card:ℝ) ≤ ε*L*t := by
  have hq' := half_pos hq
  obtain ⟨a,ha,δ,hδ,hf⟩ := stable_toll_total hR (by positivity : 0 < ε/4) hq'
  obtain ⟨B,hB,hg⟩ := stable_negative_count hR hq'
  refine ⟨B/δ,by positivity,min a (1/2),by positivity,?_⟩
  filter_upwards [hf,hg,self_mem_nhdsWithin] with u hf hg hu k hk hl hr t L S
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := hf k hk hl hr
  obtain ⟨F,hF,hh⟩ := hg k hk hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans
    ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx ox β hβ hβ' A hA v
  have hA' : 0 < A := (by positivity : 0 < B/δ).trans_le hA
  have heq : |v| = |β| *(u^3)^((2:ℝ)/5) := by
    unfold v linePrice
    rw [abs_mul,abs_of_pos (by positivity : 0 < (u^3)^((2:ℝ)/5))]
  have hv : 0 < |v| := by rw [heq]; positivity
  obtain ⟨hpE,hpF⟩ := not_or.mp hp
  obtain ⟨hb,hb'⟩ := le_min_iff.mp hβ'
  have h₁ : tollTotal S (linePath p) x j (δ*L*t) v (ε/4*L*t) := he p hpE hx ox β hb
  have h₂ := hx.toll_gain_bound ox hu hk rfl (show |β| < 1 by linarith only [hb']) (hh p hpF)
  have hg' : tollGain S 0 x (fee (linePath p) id v) j ≤ A*|v| *(δ*L*t) := by
    refine h₂.trans ?_
    calc
      _ = B*(|v| *t) := by
        rw [heq, mul_assoc B |β|,mul_assoc |β|,mul_comm _ t,
          (jump_units hu (show t = _ from rfl)).2.1]
      _ ≤ A*δ*L*(|v| *t) := mul_le_mul_of_nonneg_right (((div_le_iff₀ hδ).mp hA).trans
        (le_mul_of_one_le_right (by positivity) hl)) (by positivity)
      _ = _ := by ring
  have h₃ := h₁.maximal hx (sampleSites_finite 0 0 _ hu) (mul_pos hA' hv) hg'
  apply le_of_mul_le_mul_right _ hv
  change A*|v| *((tollMaximal S (linePath p) x j v (A*|v|)).card:ℝ) ≤ 4*(ε/4*L*t*|v|) at h₃
  linarith only [h₃]

end OracleCount.GridCone
