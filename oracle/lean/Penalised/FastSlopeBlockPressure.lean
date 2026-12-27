module
public import Penalised.FastSlopeBlockSandwich
import Mathlib.Tactic

/-! Slope block input to the pressure comparison under the model hypotheses. Extra discarded events can depend on the entire sample. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockPressure
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope SlopeBlockReady SlopeBlockUniform SlopeBlockTheorem WienerReserve WienerClock WienerEdge WienerTilt WienerBlock LossTilt SlopeBlockExpense SlopeBlockMask SlopeBlockRestricted SlopeBlockSandwich
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}
variable {j : ℝ} {k : ℕ} {c d z : ℝ}

variable {S : Bins}

theorem block (reg : Regime atTop N V H U) (hf : H1Density f)
    (P : MarkedPieces.Conditions f D S l A) (ha : 0 ≤ α) (hg : 0 ≤ γ) (k m : ℕ) :
    let c := A^γ/l^α
    ∀ᶠ i in atTop, ∃ (μ : Measure (ScanHungarian.Input (N i))) (E : Set (ScanHungarian.Input (N i))),
      IsProbabilityMeasure μ ∧ MeasurePreserving (obs f) μ (ScanPooled.data f (N i)) ∧
      MeasurePreserving driver μ wiener ∧ MeasurableSet E ∧ μ.real E ≤ 1/(N i:ℝ)^m ∧
      ∀ e ∈ S, ∀ y ∈ Ioo e.1 e.2, ∀ p ∈ Icc (V i/2) (2*V i), ∀ v, |v| ≤ 1 →
        ∀ (j : ℝ), 4 ≤ j → ∀ a, 0 ≤ a →
        let r := PressureIntegral.radius f y
        let d := spacing (V i) p v (PressureIntegral.ratio f α γ y)
        a+j*d ≤ (V i)^5 → coord y (H i) r (a+j*d) ≤ e.2 →
        ∀ E' : Set (ScanHungarian.Input (N i)), E ⊆ E' → MeasurableSet E' →
          ∀ δ > 0, μ.real E' ≤ δ^2 → ∀ ε > 0,
          Sandwich μ E' (obs f) (motion f y (H i) ∘ driver)
            α γ p v (ext f y) y (H i) r (V i) (U i) a c ε δ f j k := by
  intro c
  filter_upwards [SlopeBlockTheorem.simultaneous reg hf P ha hg k m,reg.pos,
    reg.level.eventually (eventually_ge_atTop 4),
    reg.level.eventually (eventually_ge_atTop (2*c))] with i hi hh hL hc
  obtain ⟨μ,E,hμ,hm,hV,hE,hp,hall⟩ := hi
  refine ⟨μ,E,hμ,hm,hV,hE,hp,?_⟩
  intro e he y hy p hp v hv j hj a h₀ r d hT hend E' hsub he' δ hδ hδ' ε hε
  obtain ⟨h₁,_,h₂⟩ := P.partition.proper _ (P.subset he)
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨h₁.trans hy.1.le,hy.2.le.trans h₂⟩
  have hu := P.pos.trans_le (P.lower _ hy')
  have hz : |(ext f y)^γ/(ext f y)^α| ≤ c := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (ext f y)^γ/(ext f y)^α)]
    exact (PressureIntegral.ratio_bound P ha hg hy').2
  have hd : 0 < d := by
    have hq : |v*((ext f y)^γ/(ext f y)^α)| ≤ V i/2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (hz.trans (by linarith))
    exact (WienerTilt.range hL hp.1 hq).2.2.2.1
  refine sandwich ((SlopeBlockTheorem.law hf P he hy hh).comp hV) he' hδ hδ' hj hL
    hp hv hu hz (by linarith) hε h₀ (le_refl (a+j*d)) ?_
  have hj' : 0 < j := by linarith
  filter_upwards [hall] with ω hω hw
  exact hω (fun h => hw (hsub h)) e he y hy (a+j*d) ⟨by positivity,hT⟩ hend

end OracleCount.Penalised.Extreme.Fast.SlopeBlockPressure
