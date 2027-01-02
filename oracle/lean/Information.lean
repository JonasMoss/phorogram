module

public import Information.Main
public import Information.Diagonal
public import Information.Midpoint
public import Information.SmallRateLower
public import Information.SharpRate
public import Information.SampleFactor

/-! # How much information must an empirical histogram use?

* OracleCount.Information.theorem_one proves the two risk profiles' endpoints,
  monotonicity, continuity from the right at zero and strict gain at positive rates.
* budget_iff treats arbitrary eventual budgets in nats.
* zero_rate_probability with classical_floor gives the converse in probability.
* large_budget supplies a sharp grid for any diverging normalized budget.
* small_rate gives a gain of order √r at small rates r, with one bit per block.
* lower_rate shows that no description gains more than order √r, and exact_rate combines the two.
* fixed_tendsto gives the limit for the best partition fixed before the data, and sample_factor
  the number of observations that hindsight is worth.
* classical_midpoint gives a separate Gaussian illustration.

See oracle/notes/information-lean.md for exact conventions and dependencies. -/

open Filter MeasureTheory
open scoped Topology
namespace OracleCount.Information
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ}

/-- Strong converse at zero rate. No integrability of the selected loss is needed. -/
public theorem probability_converse (hf : H1Density f)
    {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)]
    {ρ : ∀ n, Measure ((Fin n → ℝ) × Y n)} [∀ n, IsProbabilityMeasure (ρ n)]
    (hx : ∀ n, (ρ n).fst = sampleLaw f n)
    {bins : ∀ n, Y n → Bins} (hb : ∀ n y, FreePartition (bins n y))
    (hm : ∀ n, Measurable (scaledLoss f (n := n) (bins n)))
    (hfin : ∀ᶠ n in atTop, mutualInfo (ρ n) ≠ ⊤)
    (hi : Tendsto (fun n => (mutualInfo (ρ n)).toReal / widthScale n) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (ρ n).real {z | scaledLoss f (n := n) (bins n) z < baseline f - ε})
      atTop (𝓝 0) :=
  zero_rate_probability hf (classical_floor hf) hx hb hm hfin hi ε he

/-- A single grid sequence suffices however slowly the normalized budget diverges. -/
public theorem diverging_budget (hf : H1Density f) {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) :
    ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 (sharpC * J f)) ∧
      ∀ᶠ n in atTop, menuBound f n (widthScale n*w n) (R n) ∧
        fits f n (widthScale n*w n) (R n) := by
  obtain ⟨G,hG,hb,hl⟩ := large_budget hf hw
  refine ⟨_,hl,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0] with n hn hn0
  have hm := grid_menuBound hf hn0 (hG n) hn
  exact ⟨hm,fits_of_menu hf hm⟩

end OracleCount.Information
