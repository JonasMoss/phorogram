module
public import Penalised.FastSlopeBlockMask
import Mathlib.Tactic

/-! Restrict both Brownian comparisons on an arbitrary coupling, with no independence condition. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockRestricted
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope SlopeBlockReady SlopeBlockUniform SlopeBlockTheorem WienerReserve WienerClock WienerEdge WienerTilt WienerBlock LossTilt SlopeBlockExpense SlopeBlockMask
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}
variable {j k : ℕ} {c d z : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Set Ω} {V₀ : Ω → Path}

theorem block (hV : MeasurePreserving V₀ μ wiener) (he : MeasurableSet E)
    (hδ : 0 < δ) (hh : μ.real E ≤ δ^2) (hj : 4 ≤ j) (hL : 4 ≤ L)
    (hp : L/2 ≤ p) (hv : |v*z| ≤ L/2) (hk : |z| ≤ c) (hε : 0 < ε) (ha : 0 ≤ a) :
    let d := spacing L p v z
    ∃ F G : Ω → ℝ, Integrable F μ ∧ Integrable G μ ∧
      (∀ ω ∈ E, F ω = 0 ∧ G ω = 0) ∧
      (∀ ω ∉ E, ∀ D, Fits 0 j D →
        F ω ≤ WienerPhysical.expense L p v z (V₀ ω) (WienerAffine.stretch a (√d) D)) ∧
      (∀ ω ∉ E, ∃ D, Fits 0 j D ∧
        WienerPhysical.expense L p v z (V₀ ω) (WienerAffine.stretch a (√d) D) ≤ G ω) ∧
      (j*d)*(phi L p v z - ε) - p*j*(K+2)*δ ≤ (∫ ω, F ω ∂μ) ∧
      (∫ ω, G ω ∂μ) ≤ (j*d)*(phi L p v z + ε + WienerTilt.penalty L v c*K) +
        p*WienerRepair.price + p*j*(K+2)*δ := by
  obtain ⟨F,G,hF,hG,hl,hu,h₁,h₂⟩ := WienerPhysical.block hj hL hp hv hk hε ha
  obtain ⟨_,hq,_,hd,_⟩ := WienerTilt.range hL hp hv
  let d := spacing L p v z
  let U := look a d ∘ V₀
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
  have hr := zero_lt_one.trans_le hj'
  have hU : MeasurePreserving U μ wiener := (WienerClock.law ha hd).comp hV
  let R := SlopeBlockMask.allowance j p δ U E
  obtain ⟨hi,ht⟩ := SlopeBlockMask.average hj' hq hδ hU he hh
  have hn (ω : Ω) (h : ω ∉ E) : 0 ≤ R ω := SlopeBlockMask.nonneg hq hδ h j U
  have hx (ω : Ω) (h : ω ∈ E) : F (V₀ ω) ≤ R ω ∧ -G (V₀ ω) ≤ R ω := by
    obtain ⟨D,hD,hh'⟩ := hu (V₀ ω)
    have hy := hl (V₀ ω) D hD
    have hc := abs_le.mp (SlopeBlockExpense.expense hL hp hv hr hδ a (V₀ ω) hD)
    unfold R SlopeBlockMask.allowance U
    rw [Set.indicator_of_mem h,Function.comp_apply]
    exact ⟨hy.trans hc.2,neg_le.mp (hc.1.trans hh')⟩
  have h₃ := hV.integrable_comp_of_integrable hF
  have h₄ := hV.integrable_comp_of_integrable hG
  refine ⟨Eᶜ.indicator (F ∘ V₀),Eᶜ.indicator (G ∘ V₀),h₃.indicator he.compl,
    h₄.indicator he.compl,?_,?_,?_,?_,?_⟩
  · intro ω h
    simp [h]
  · intro ω h D hD
    rw [Set.indicator_of_mem (mem_compl h)]
    exact hl _ D hD
  · intro ω h
    rw [Set.indicator_of_mem (mem_compl h)]
    exact hu _
  · have hy := masked h₃ hi he hn (fun ω h => (hx ω h).1)
    rw [show (∫ ω, (F ∘ V₀) ω ∂μ) = ∫ W, F W ∂wiener from WienerClock.avg hV hF] at hy
    linarith only [hy,h₁,ht]
  have hy := masked h₄.neg hi he hn (fun ω h => (hx ω h).2)
  simp only [Set.indicator_neg',Pi.neg_apply,integral_neg] at hy
  rw [show (∫ ω, (G ∘ V₀) ω ∂μ) = ∫ W, G W ∂wiener from WienerClock.avg hV hG] at hy
  linarith only [hy,h₂,ht]

end OracleCount.Penalised.Extreme.Fast.SlopeBlockRestricted
