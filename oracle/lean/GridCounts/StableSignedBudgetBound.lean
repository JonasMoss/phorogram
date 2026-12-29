module
public import GridCounts.StableSigned
public import GridCounts.StableMarkMass
import Mathlib.Tactic

/-! # Combining signed count and width bounds

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
One more application of Markov’s inequality absorbs the random
part of the width budget. The same event applies to all sufficiently
small prices of either sign.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local Filter
open scoped Topology

theorem stable_budget_tail {t u q C : ℝ} {k : ℕ} (ht : 0 < t) (hq : 0 < q) (hC : 0 < C)
    (hb : ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧ (∫ p, V p ∂lineLaw) ≤ C*t ∧
      ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j → markBudget t x j ≤ 2*j+V p) :
    ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
      turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
        markBudget t x j ≤ 2*j+C/q*t := by
  let A := C/q
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨V,hV,hmean,hv⟩ := hb
  have htail : lineLaw.real {p | A*t ≤ V p} ≤ q := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hA ht)
    refine ((mul_meas_ge_le_integral_of_nonneg
      (hv.mono fun p hp => hp.1) hV _).trans hmean).trans_eq ?_
    unfold A
    field_simp
  let Z := {p | ¬ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
    turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
      markBudget t x j ≤ 2*j+V p}
  have hn : lineLaw.real Z = 0 := by
    have hZ : lineLaw Z = 0 := ae_iff.mp (hv.mono fun p hp => hp.2)
    rw [measureReal_def,hZ,ENNReal.toReal_zero]
  refine ⟨{p | A*t ≤ V p} ∪ Z,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [hn,add_zero]
    exact htail
  intro p hp x j hx
  have hp' : p ∉ Z := fun hz => hp (.inr hz)
  have hV' : V p < A*t := not_le.mp fun hv => hp (.inl hv)
  exact ((not_not.mp hp') hx).trans (add_le_add le_rfl hV'.le)

theorem stable_signed_budget_of_budget {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q)
    (hb : ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
      ∃ V : Path × Path → ℝ, Integrable V lineLaw ∧
        (∫ p, V p ∂lineLaw) ≤ C * (1/u)^((1:ℝ)/5) ∧
        ∀ᵐ p ∂lineLaw, 0 ≤ V p ∧ ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
          markBudget ((1/u)^((1:ℝ)/5)) x j ≤ 2*j+V p) :
    ∃ K > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃β : ℝ⦄, |β| ≤ h →
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
            BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j →
              markBudget t x j ≤ K*t ∧ turnNear (latticeSites 0 u) 0 (u*k)
                (δ*((k:ℝ)*u)*u) (linePath p) x j := by
  obtain ⟨C,hC,hb⟩ := hb
  obtain ⟨K,hK,hs⟩ := stable_signed hR (half_pos hq)
  let A := C/(q/2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨2*K+A,by positivity,fun δ hδ => ?_⟩
  filter_upwards [hs δ hδ] with h hs
  filter_upwards [hs,hb,self_mem_nhdsWithin] with u hs hb hu k hk hl hr
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,hgood⟩ := hs k hk hl hr
  obtain ⟨F,hF,hbound⟩ := stable_budget_tail ht (half_pos hq) hC (hb k hk hr)
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ?_,?_⟩
  · exact (add_le_add hE hF).trans_eq (add_halves _)
  intro p hp β hβ x j hx hb'
  obtain ⟨hj,hx',hc⟩ := hgood p (fun he => hp (.inl he)) hβ hx hb'
  have hb₁ := hc.trans (add_le_add le_rfl (min_le_right _ _))
  have hb₂ := hc.trans (add_le_add le_rfl (min_le_left _ _))
  refine ⟨?_,hx',hb₂⟩
  have hcost := hbound p (fun hf => hp (.inr hf)) (x := x) (j := j) ⟨hx',hb₁⟩
  change markBudget t x j ≤ 2*j+A*t at hcost
  change markBudget t x j ≤ (2*K+A)*t
  change (j:ℝ) ≤ K*t at hj
  linarith only [hcost,hj]

end OracleCount.GridCone
