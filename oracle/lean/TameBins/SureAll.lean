module

public import TameBins.SureCritical
import Mathlib.Tactic

/-!
# The laws along almost every sequence, for all densities of the class

`sure_contents_law`: the contents law with failure probabilities that have a finite sum. `total_ae`: along
almost every sequence of observations, the numbers of bins of all best histograms follow the formula.
`contents_ae`: the same for the shares of the bins with `k` observations. `tame_total_ae`,
`tame_contents_ae`: the same for tame densities.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends TameBins.Total

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ}

/-- **The contents law off rare events**, for all densities of the class. -/
theorem sure_contents_law : SureContentsLaw := by
  obtain ⟨π, h1, h2, h3, h4, h5⟩ := contents_law
  obtain ⟨π', h1', h2', h3', h4', h5'⟩ := sure_contents_all
  refine ⟨π, h1, h2, h3, h4, fun f D hf hl hD hs _ ε hε => ?_⟩
  have h0 : 1 ≤ index f := le_self_add
  have hπ := (h1 (index f) h0).2.summable
  by_cases h : index f = 3 / 2
  · have key : Surely f D fun _ c => ∑' k, |share c (k + 1) - OracleCount.borelMass (k + 1)| ≤ ε := by
      by_cases hr : Integrable (rate f)
      · exact (finite_sure hf hD hs hr hε).mono hf.density
          (.of_forall fun n X hX => ⟨hX.1, fun c hc => (hX.2 c hc).2⟩)
      · exact (critical_sure hf hl hD h hr hε).mono hf.density
          (.of_forall fun n X hX => ⟨hX.1, fun c hc => (hX.2 c hc).2⟩)
    refine key.mono hf.density (.of_forall fun n X hX => ⟨hX.1, fun c hc => ?_⟩)
    refine le_of_eq_of_le (tsum_congr fun k => ?_) (hX.2 c hc)
    rw [h3 _ h.ge (k + 1) (by omega)]
  · exact surely_center hf.density (h1' (index f) h0).2.summable hπ
      (fun ε hε => h5' f D hf hl hD hs h ε hε) (h5 f D hf hl hD hs) hε

/-- **Along almost every sequence** the numbers of bins of all best histograms follow the formula. -/
theorem total_ae (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hs : ∃ x, deriv f x ≠ 0) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧
        ∀ c ∈ best f D fun i : Fin n => ω i, gapTo ρ f n c ≤ ε :=
  (sure_total_law hρ hf hl hD hs).ae hf.density

/-- **The same for tame densities.** -/
theorem tame_total_ae.{u, v} (hρ : IsProfile ρ) (L : FirstOrder.Language.{u, v}) [L.Structure ℝ]
    (hL : OMinimal L) (he : DefinableFun L Real.exp) (hd : DefinableFun L f) (hf : Density f)
    (hD : IsDomain f D) (hs : ∃ x, deriv f x ≠ 0) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧
        ∀ c ∈ best f D fun i : Fin n => ω i, gapTo ρ f n c ≤ ε :=
  total_ae hρ (tame_shape L hL f hd hf) (tame_logShape L hL he f hd hf) hD hs

/-- **The contents along almost every sequence.** One family of laws serves for all densities. -/
theorem contents_ae : ∃ π : ℝ≥0∞ → ℕ → ℝ,
    (∀ p, 1 ≤ p → (∀ k, 0 ≤ π p k) ∧ HasSum (fun k => π p (k + 1)) 1) ∧
    (∀ k, 1 ≤ k → π 1 k = sparse k) ∧
    (∀ p, 3 / 2 ≤ p → ∀ k, 1 ≤ k → π p k = OracleCount.borelMass k) ∧
    (∀ k, 1 ≤ k → ContinuousOn (fun p => π p k) (Ici 1)) ∧
    ∀ f D, Shape f → LogShape f → IsDomain f D → (∃ x, deriv f x ≠ 0) →
      ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (best f D fun i : Fin n => ω i).Nonempty ∧ ∀ c ∈ best f D fun i : Fin n => ω i,
          ∑' k, |share c (k + 1) - π (index f) (k + 1)| ≤ ε := by
  obtain ⟨π, h1, h2, h3, h4, h5⟩ := sure_contents_law
  exact ⟨π, h1, h2, h3, h4, fun f D hf hl hD hs =>
    ae_tendsto hf.density fun ε hε => h5 f D hf hl hD hs (mem_univ _) ε hε⟩

/-- **The same for tame densities**, with one family of laws for all o-minimal structures. -/
theorem tame_contents_ae.{u, v} : ∃ π : ℝ≥0∞ → ℕ → ℝ,
    (∀ p, 1 ≤ p → (∀ k, 0 ≤ π p k) ∧ HasSum (fun k => π p (k + 1)) 1) ∧
    (∀ k, 1 ≤ k → π 1 k = sparse k) ∧
    (∀ p, 3 / 2 ≤ p → ∀ k, 1 ≤ k → π p k = OracleCount.borelMass k) ∧
    (∀ k, 1 ≤ k → ContinuousOn (fun p => π p k) (Ici 1)) ∧
    ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], OMinimal L → DefinableFun L Real.exp →
      ∀ f D, DefinableFun L f → Density f → IsDomain f D → (∃ x, deriv f x ≠ 0) →
      ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (best f D fun i : Fin n => ω i).Nonempty ∧ ∀ c ∈ best f D fun i : Fin n => ω i,
          ∑' k, |share c (k + 1) - π (index f) (k + 1)| ≤ ε := by
  obtain ⟨π, h1, h2, h3, h4, h5⟩ := contents_ae
  exact ⟨π, h1, h2, h3, h4, fun L _ hL he f D hd hf hD hs =>
    h5 f D (tame_shape L hL f hd hf) (tame_logShape L hL he f hd hf) hD hs⟩

/-- **The number of bins at index `3/2`** with an infinite integral, along almost every sequence. -/
theorem critical_ae (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hidx : index f = 3 / 2) (hr : ¬Integrable (rate f)) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧ ∀ c ∈ best f D fun i : Fin n => ω i,
        |(c.length : ℝ) / ((n : ℝ) ^ (2 / 3 : ℝ) *
          ∫ x in {x | 1 ≤ n * (Metric.infDist x (insert 0 (poles f)) * f x)}, rate f x) -
            OracleCount.SharpCount.countC| ≤ ε :=
  ae_tendsto hf.density fun ε hε => (critical_sure hf hl hD hidx hr hε).mono hf.density
    (.of_forall fun n X hX => ⟨hX.1, fun c hc => by
      have h := (hX.2 c hc).1
      simp only [integral_top hf.density] at h
      exact h⟩)

end TameBins.Sure
