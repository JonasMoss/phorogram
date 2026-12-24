import ResidualRule

/-! Audit of the residual rule without a bound on the number of bins (issue 4). Run
`lake build +ResidualRule:olean` and then `lake env lean oracle/lean/ResidualRuleCheck.lean` from
the repository root. -/

open MeasureTheory Filter
open scoped Topology
open OracleCount OracleCount.GeneralPilot OracleCount.Intrinsic OracleCount.Intrinsic.Dyadic

/-- The theorem of issue 4 for its own rule. The rule is one sequence of measurable functions of the
sample. It is fixed before the density. -/
example : ∃ H : ∀ n, (Fin n → ℝ) → Bins,
    (∀ n X, FreePartition (H n X) ∧ H n X ∈ allowed n X ∧
      ∀ B ∈ allowed n X, ownResidual n X (H n X) ≤ ownResidual n X B) ∧
    ∀ f, H1Density f →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (histLoss f X (H n X) - oracleLoss f X) ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨H,h,-⟩ := Dyadic.exists_rule
  exact ⟨H,fun n X => ⟨(allowed_valid ((h n).2 X).1).2,(h n).2 X⟩,
    fun f hf => (residual_sharp h hf).2.2⟩

/-- The menu: partitions of [0,1) on the grid of `cells n` cells, no bin across a forced cut. -/
example (n : ℕ) (X : Fin n → ℝ) (B : Bins) : B ∈ allowed n X ↔
    FreePartition B ∧ Cuts.OnGrid n B ∧ Cuts.Pinned (Cuts.points (depth (rule n X))) B := path_iff

/-- For almost every sample the number of blocks minimizes the unbiased risk score. -/
example {f : ℝ → ℝ} (h : H1Density f) (n : ℕ) : ∀ᵐ X ∂sampleLaw f n, ∀ j,
    countScore (counts X) (rule n X) ≤ countScore (counts X) j := by
  filter_upwards [box_ae h n] with X hX j
  obtain ⟨x,hx⟩ := hX
  have := wins n x j
  unfold rule
  rw [counts_box hx,countScore_eq,countScore_eq]
  exact this

#print axioms forced_mem
#print axioms forced_loss
#print axioms capped_cases
#print axioms Dyadic.exists_rule
#print axioms rule_integrable
#print axioms residual_upper
#print axioms residual_sharp
