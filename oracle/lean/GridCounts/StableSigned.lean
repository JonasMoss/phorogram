module
public import GridCounts.StableSignedCost
import Mathlib.Tactic

/-! # Uniform count and zero-price cost for signed optimizers

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
A second moment estimate at a single negative price yields one
exceptional set for every optimizer and every sufficiently small
price of either sign on the same window.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local Filter
open scoped Topology

theorem stable_negative_count {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        (lineBins k u (-1) p:ℝ) ≤ K*(1/u)^((1:ℝ)/5) := by
  obtain ⟨B,hB,hm⟩ := jump_second R (zero_lt_one.trans_le hR)
  let K := √(B/q)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin] with u hm hu k hk hr
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  let V := fun p => (lineBins k u (-1) p : ℝ)^2
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨hi,he⟩ := hm (-1) (by norm_num) k hk hr
  have htail : lineLaw.real {p | (K*t)^2 ≤ V p} ≤ q := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos (mul_pos hK ht))
    refine ((mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun p => sq_nonneg _) hi _).trans he).trans_eq ?_
    rw [mul_pow,show K^2 = B/q from sq_sqrt (by positivity)]
    change B*t^2 = _
    field_simp
  refine ⟨_,htail,fun p hp => ?_⟩
  exact le_of_sq_le_sq (not_le.mp hp).le (mul_pos hK ht).le

theorem stable_signed {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃β : ℝ⦄, |β| ≤ h →
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
            BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j →
              (j:ℝ) ≤ K*t ∧ turnNear (latticeSites 0 u) 0 (u*k)
                (min (δ*((k:ℝ)*u)*u) (1/4)) (linePath p) x j := by
  obtain ⟨K,hK,hm⟩ := stable_negative_count hR hq
  refine ⟨K,hK,fun δ hδ => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos hδ hK))] with h hh
  have hh₀ := hh.1
  have hh₁ := lt_min_iff.mp hh.2
  have hKh : K*h ≤ δ := ((lt_div_iff₀' hK).mp hh₁.2).le
  filter_upwards [hm,Ioo_mem_nhdsGT (show 0 < (1/4:ℝ)/(K*h) by positivity)]
    with u hm hu k hk hl hr
  have hu₀ := hu.1
  obtain ⟨E,htail,hc⟩ := hm k hk hr
  have hδ' : K*h*u ≤ min (δ*((k:ℝ)*u)*u) (1/4) :=
    le_min (mul_le_mul_of_nonneg_right (hKh.trans (le_mul_of_one_le_right hδ.le hl)) hu₀.le)
      ((lt_div_iff₀' (mul_pos hK hh₀)).mp hu.2).le
  refine ⟨_,htail,?_⟩
  intro p hp β hβ x j hx hb
  obtain ⟨hj,hx',hcost⟩ := signed_cost hk hu₀ rfl hh₁.1 hβ (hc p hp) hx hb
  exact ⟨hj,hx',hcost.trans (add_le_add le_rfl hδ')⟩

end OracleCount.GridCone
