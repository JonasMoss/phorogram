module
public import Penalised.FastSlopeBlockRestricted
import Mathlib.Tactic

/-! Integrable bounds for empirical comparisons that are active on the good event and set to zero elsewhere. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockSandwich
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope SlopeBlockReady SlopeBlockUniform SlopeBlockTheorem WienerReserve WienerClock WienerEdge WienerTilt WienerBlock LossTilt SlopeBlockExpense SlopeBlockMask SlopeBlockRestricted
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

variable {data : Ω → Fin n → ℝ}

/-- The outside event is arbitrary, subject only to the stated probability and
accuracy bounds. The witness can be chosen after seeing the full coupling. -/
def Sandwich (μ : Measure Ω) (E : Set Ω) (data : Ω → Fin n → ℝ) (V₀ : Ω → Path)
    (α γ p v u y h r L w a c ε δ : ℝ) (f : ℝ → ℝ) (j k : ℕ) :=
  let z := u^γ/u^α
  let d := spacing L p v z
  let span := (j:ℝ)*d
  let price := u^α*(p*j*(K+2)*δ)+span*(1/L^k)
  ∃ F G : Ω → ℝ, Integrable F μ ∧ Integrable G μ ∧
    (∀ ω ∈ E, F ω ≤ 0 ∧ 0 ≤ G ω) ∧
    (∀ᵐ ω ∂μ, ω ∉ E →
      (∀ D, Fits 0 j D → F ω ≤ SlopeBlockUniform.charge α γ p v u y h r L f (data ω)
        (V₀ ω) a (a+span) (WienerAffine.stretch a (√d) D)) ∧
      ∃ D, Fits 0 j D ∧
        Feasible w (coord y h r a) (coord y h r (a+span))
          (SlopeBlockPatch.cells y h r (WienerAffine.stretch a (√d) D)) ∧
        SlopeBlockUniform.charge α γ p v u y h r L f (data ω) (V₀ ω) a (a+span)
          (WienerAffine.stretch a (√d) D) ≤ G ω) ∧
    u^α*(span*(phi L p v z - ε)) - price ≤ (∫ ω, F ω ∂μ) ∧
    (∫ ω, G ω ∂μ) ≤ u^α*(span*(phi L p v z + ε + WienerTilt.penalty L v c*K)
      + p*WienerRepair.price) + price

theorem sandwich (hV : MeasurePreserving V₀ μ wiener) (he : MeasurableSet E)
    (hδ : 0 < δ) (hh : μ.real E ≤ δ^2) (hj : 4 ≤ j) (hL : 4 ≤ L)
    (hp : p ∈ Icc (L/2) (2*L)) (hv : |v| ≤ 1) (hu : 0 < u)
    (hk : |u^γ/u^α| ≤ c) (hc : c ≤ L/2) (hε : 0 < ε) (ha : 0 ≤ a)
    (hend : a+j*spacing L p v (u^γ/u^α) ≤ T)
    (hall : ∀ᵐ ω ∂μ, ω ∉ E → Accurate α γ u y h r L w T k f (data ω) (V₀ ω)) :
    Sandwich μ E data V₀ α γ p v u y h r L w a c ε δ f j k := by
  have hq : |v*(u^γ/u^α)| ≤ L/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (hk.trans hc)
  have hd := spacing_mem hL hp hq
  let d := spacing L p v (u^γ/u^α)
  have hd' : 0 < d := (by norm_num : (0:ℝ) < 1/2).trans_le hd.1
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have h₁ : a < a+j*d := lt_add_of_pos_right _ (mul_pos hj' hd')
  have h₂ : |p| ≤ 2*L := by rw [abs_of_nonneg (by linarith [hp.1] : 0 ≤ p)];exact hp.2
  obtain ⟨F,G,hF,hG,hz,hl,hr,h₃,h₄⟩ := SlopeBlockRestricted.block hV he hδ hh hj
    hL hp.1 hq hk hε ha
  have hU := (rpow_pos_of_pos hu α).le
  let error := (j:ℝ)*d*(1/L^k)
  have hi := integrable_const (μ := μ) error
  have hpos : 0 ≤ error := by
    have : 0 < L := by linarith
    unfold error
    positivity
  refine ⟨fun ω => u^α*F ω-error,fun ω => u^α*G ω+error,
    (hF.const_mul _).sub hi,(hG.const_mul _).add hi,?_,?_,?_,?_⟩
  · intro ω hw
    simp only [(hz _ hw).1,(hz _ hw).2,mul_zero,zero_add,zero_sub,neg_nonpos]
    exact ⟨hpos,hpos⟩
  · filter_upwards [hall] with ω hω hw
    have H := hω hw
    have h (D) (hD : Fits 0 j D) := abs_le.mp (H.approx ha h₁ hend (stretch hD a hd) h₂ hv)
    simp only [add_sub_cancel_left] at h
    constructor
    · intro D hD
      exact sub_le_iff_le_add.mpr ((mul_le_mul_of_nonneg_left (hl ω hw D hD) hU).trans
        (by linarith only [(h D hD).1]))
    obtain ⟨D,hD,hD'⟩ := hr ω hw
    exact ⟨D,hD,H.legal ha h₁ hend (stretch hD a hd),
      (sub_le_iff_le_add'.mp (h D hD).2).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left hD' hU) _)⟩
  · rw [integral_sub (hF.const_mul _) hi,integral_const_mul,integral_const,probReal_univ,one_smul]
    unfold error d
    linarith only [mul_le_mul_of_nonneg_left h₃ hU]
  rw [integral_add (hG.const_mul _) hi,integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold error d
  linarith only [mul_le_mul_of_nonneg_left h₄ hU]

end OracleCount.Penalised.Extreme.Fast.SlopeBlockSandwich
