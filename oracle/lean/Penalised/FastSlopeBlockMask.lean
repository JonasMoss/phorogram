module
public import Penalised.FastSlopeBlockExpense
import Mathlib.Tactic

/-! A joint event of probability at most δ² costs at most p T (K+2) δ in expected Brownian expense. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockMask
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope SlopeBlockReady SlopeBlockUniform SlopeBlockTheorem WienerReserve WienerClock WienerEdge WienerTilt WienerBlock LossTilt SlopeBlockExpense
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

def allowance (T p δ : ℝ) (V₀ : Ω → Path) (E : Set Ω) (ω : Ω) :=
  p*(δ*reserve T (V₀ ω) + E.indicator (fun _ => 2*T/δ) ω)

theorem average (ht : 1 ≤ T) (hp : 0 < p) (hδ : 0 < δ) (hV : MeasurePreserving V₀ μ wiener)
    (he : MeasurableSet E) (hh : μ.real E ≤ δ^2) :
    Integrable (allowance T p δ V₀ E) μ ∧
    (∫ ω, allowance T p δ V₀ E ω ∂μ) ≤ p*T*(K+2)*δ := by
  have hi : Integrable (fun ω => reserve T (V₀ ω)) μ := hV.integrable_comp_of_integrable (reserve_int T)
  have hj := (integrable_const (μ := μ) (2*T/δ)).indicator he
  have hc : μ.real E * (2*T/δ) ≤ δ*(2*T) := by
    have := zero_lt_one.trans_le ht
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*T/δ)).trans_eq (by field_simp)
  refine ⟨((hi.const_mul δ).add hj).const_mul p,?_⟩
  unfold allowance
  rw [integral_const_mul,integral_add (hi.const_mul δ) hj,integral_const_mul,
    integral_indicator_const _ he,smul_eq_mul]
  erw [WienerClock.avg hV (reserve_int T)]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (mean_le ht) hδ.le) hc)
    hp.le).trans_eq (by ring)

omit [MeasurableSpace Ω] in
theorem nonneg {ω : Ω} (hp : 0 < p) (hδ : 0 < δ) (h : ω ∉ E) (T : ℝ) (V₀ : Ω → Path) :
    0 ≤ allowance T p δ V₀ E ω := by
  have hr : 0 ≤ reserve T (V₀ ω) :=
    Finset.sum_nonneg fun _ _ => by unfold unitCost; positivity
  rw [allowance,Set.indicator_of_notMem h]
  positivity

omit [IsProbabilityMeasure μ] in
theorem masked {F G : Ω → ℝ} (hi : Integrable F μ) (hj : Integrable G μ)
    (he : MeasurableSet E) (hn : ∀ ω ∉ E, 0 ≤ G ω)
    (hc : ∀ ω ∈ E, F ω ≤ G ω) :
    (∫ ω, F ω ∂μ) ≤ (∫ ω, Eᶜ.indicator F ω ∂μ) + ∫ ω, G ω ∂μ := by
  rw [← integral_add (hi.indicator he.compl) hj]
  refine integral_mono hi ((hi.indicator he.compl).add hj) (fun ω => ?_)
  by_cases h : ω ∈ E
  · rw [Set.indicator_of_notMem (notMem_compl_iff.mpr h),zero_add]
    exact hc _ h
  rw [Set.indicator_of_mem (mem_compl h)]
  exact le_add_of_nonneg_right (hn _ h)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockMask
