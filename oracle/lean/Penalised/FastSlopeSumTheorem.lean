module
public import Penalised.FastSlopeSumBundle
import Mathlib.Tactic

/-! Comparison at pressure precision, for all regular tiles together on the same observation. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTheorem
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}

/-- A deterministic tiling for each price and tilt. Each choice works on the
same law and permits enlarging the exceptional event after fixing the tiles. -/
theorem all_slopes (reg : Regime atTop N V H U) (hf : H1Density f)
    (P : Conditions f D S l A) (ha : 0 ≤ α) (hg : 0 ≤ γ) (m : ℕ) :
    ∀ᶠ i in atTop, ∃ (μ : Measure (ScanHungarian.Input (N i))) (E : Set (ScanHungarian.Input (N i))),
      IsProbabilityMeasure μ ∧ MeasurePreserving (obs f) μ (ScanPooled.data f (N i)) ∧
      MeasurePreserving driver μ wiener ∧ MeasurableSet E ∧ μ.real E ≤ 1/(N i:ℝ)^m ∧
      μ.real E ≤ (1/(V i)^5)^2 ∧
      ∀ p ∈ Icc (V i/2) (2*V i), ∀ v, |v| ≤ 1 →
        ∃ G : Finset ℝ, Tiling G S (tileWidth (H i) (V i)) ∧
          ∀ E' : Set (ScanHungarian.Input (N i)), E ⊆ E' → MeasurableSet E' →
            μ.real E' ≤ (1/(V i)^5)^2 →
            Bundle μ E' (obs f) S G f α γ (U i) (H i) (V i) p v := by
  filter_upwards [SlopeBlockRepair.block reg hf P ha hg 4 (m+20),reg.pos,
    reg.level.eventually (eventually_ge_atTop 4),bounded reg P ha hg,SlopeSumBudget.fail reg,
    (tendsto_natCast_atTop_atTop.comp reg.size).eventually (eventually_ge_atTop (1:ℝ))]
    with i hi hh hl hB hδ hn
  have hL : 0 < V i := by linarith
  change 1 ≤ (N i:ℝ) at hn
  have hn' : 0 < (N i:ℝ) := zero_lt_one.trans_le hn
  obtain ⟨μ,E,hμ,hm,hV,hE,hp,hall⟩ := hi
  have hprob (k : ℕ) (hk : k ≤ m+20) := hp.trans
    (one_div_le_one_div_of_le (pow_pos hn' k) (pow_le_pow_right₀ hn hk))
  refine ⟨μ,E,hμ,hm,hV,hE,hprob m (by omega),(hprob 20 (by omega)).trans hδ,?_⟩
  intro p hp v hv
  obtain ⟨G,hG,hq⟩ := quadrature P hB hh hl hp hv
  refine ⟨G,hG,fun E' hsub he' hsmall => collect hG hq ?_⟩
  intro x hx
  obtain ⟨e,he,hl',hu'⟩ := hG.inside x hx
  have ht : 0 < tileWidth (H i) (V i) := by unfold tileWidth; positivity
  have hx' : x ∈ Ioo e.1 e.2 := ⟨hl',(lt_add_of_pos_right _ ht).trans hu'⟩
  obtain ⟨hr,h₁,h₂⟩ := (hB e he).scale _ hx'
  obtain ⟨hs,hc⟩ := sized hl hr h₁ h₂
  apply SlopeSumPatch.estimate (hB e he) hx' hp
  exact hall e he x hx' p hp v hv 0 le_rfl _ hs (by rwa [zero_add]) (by
    rw [endpoint hr];exact hu'.le) E' hsub he' _ (by positivity) hsmall _ (by positivity)

end OracleCount.Penalised.Extreme.Fast.SlopeSumTheorem
