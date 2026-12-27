module
public import Penalised.FastSlopeBlockSpan
import Mathlib.Tactic

/-! One feasible zero-tilt competitor for every tested tilted patch on exactly the same physical span. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockPair
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget SlopeBlockSlope SlopeBlockReady SlopeBlockUniform SlopeBlockTheorem WienerReserve WienerClock WienerEdge WienerTilt WienerBlock LossTilt SlopeBlockExpense SlopeBlockMask SlopeBlockRestricted SlopeBlockSandwich SlopeBlockSpan
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}
variable {j : ℝ} {k : ℕ} {c d z : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Set Ω} {V₀ : Ω → Path}

variable {data : Ω → Fin n → ℝ}

theorem physical_width (hh : 0 < h) (hr : 0 < r) (hd : 0 < d)
    (hD : Fits 0 (T/d) D) (y a : ℝ) :
    ∀ e ∈ SlopeBlockPatch.cells y h r (WienerAffine.stretch a (√d) D),
      e.2-e.1 ∈ Icc (h*r*d/2) (2*(h*r*d)) := by
  intro _ he
  obtain ⟨_,he',rfl⟩ := Finset.mem_image.mp he
  obtain ⟨e,hm,rfl⟩ := Finset.mem_image.mp he'
  change coord y h r (WienerAffine.atTime a (√d) e.2) -
    coord y h r (WienerAffine.atTime a (√d) e.1) ∈ _
  rw [length_eq,WienerAffine.atTime,WienerAffine.atTime,sq_sqrt hd.le,
    add_sub_add_left_eq_sub,← mul_sub,← mul_assoc]
  obtain ⟨hl,hu⟩ := hD.2 e hm
  have hp : 0 ≤ h*r*d := by positivity
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hl hp],
    by linarith only [mul_le_mul_of_nonneg_left hu hp]⟩

def Repair (μ : Measure Ω) (E : Set Ω) (data : Ω → Fin n → ℝ)
    (α γ p v u y h r L w a T ε δ : ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  let z := u^γ/u^α
  let d := spacing L p v z
  ∃ R : Ω → ℝ, Integrable R μ ∧ (∀ ω ∈ E, 0 ≤ R ω) ∧
    (∀ᵐ ω ∂μ, ω ∉ E → ∃ C, Feasible w (coord y h r a) (coord y h r (a+T)) C ∧
      SlopeBlockSpan.Range y h r a T (spacing L p 0 z) C ∧
      ∀ D, SlopeBlockSpan.Range y h r a T d D →
        PressureValue.scoreAt α γ f h L p v (data ω) D ≤
          h*criterion α p (data ω) C + h*R ω) ∧
    (∫ ω, R ω ∂μ) + u^α*T*PressureTilt.inc (PressureTuple.F WienerPool.pool) L p (v*z) ≤
      u^α*(2*T*ε + p*WienerRepair.price + 4*p*T*(K+2)*δ) + 2*T*(1/L^k)

omit [IsProbabilityMeasure μ] in
theorem compare (hh : 0 < h) (hr : 0 < r) (hu : 0 < u) (hp : 0 ≤ p) (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hd : 1/2 ≤ spacing L p v (u^γ/u^α))
    (hd' : 1/2 ≤ spacing L p 0 (u^γ/u^α))
    (h₁ : Sandwich μ E data V₀ α γ p v u y h r L w a c ε δ f
      (T/spacing L p v (u^γ/u^α)) k)
    (h₂ : Sandwich μ E data V₀ α γ p 0 u y h r L w a c ε δ f
      (T/spacing L p 0 (u^γ/u^α)) k) :
    Repair μ E data α γ p v u y h r L w a T ε δ f k := by
  have h₃ := (by norm_num : (0:ℝ) < 1/2).trans_le hd
  have h₄ := (by norm_num : (0:ℝ) < 1/2).trans_le hd'
  simp only [Sandwich,div_mul_cancel₀ _ h₃.ne',div_mul_cancel₀ _ h₄.ne'] at h₁ h₂
  obtain ⟨A,_,hA,_,h₅,h₇,h₉,_⟩ := h₁
  obtain ⟨_,G,_,hG,h₆,h₈,_,h₁₀⟩ := h₂
  refine ⟨fun ω => G ω-A ω,hG.sub hA,fun ω he => sub_nonneg.mpr
    ((h₅ ω he).1.trans (h₆ ω he).2),?_,?_⟩
  · filter_upwards [h₇,h₈] with ω ha hb he
    obtain ⟨C,hC,hF,hq⟩ := (hb he).2
    refine ⟨_,hF,⟨hF.1,physical_width hh hr h₄ hC y a⟩,fun D hD => ?_⟩
    obtain ⟨D',hD',rfl⟩ := represent hh hr h₃ hD
    have hl := (ha he).1 _ hD'
    rw [SlopeBlockUniform.charge,PressureValue.scoreAt,zero_mul,sub_zero,
      mul_div_cancel_left₀ _ hh.ne'] at hq
    rw [SlopeBlockUniform.charge] at hl
    rw [← div_le_div_iff_of_pos_right hh,add_div,mul_div_cancel_left₀ _ hh.ne',
      mul_div_cancel_left₀ _ hh.ne']
    linarith only [hl,hq]
  rw [integral_sub hG hA]
  have hk : 0 ≤ K+2 := by linarith only [WienerReserve.one]
  have hj : T/spacing L p v (u^γ/u^α) + T/spacing L p 0 (u^γ/u^α) ≤ 4*T := by
    refine (add_le_add (div_le_div_of_nonneg_left hT (by norm_num) hd)
      (div_le_div_of_nonneg_left hT (by norm_num) hd')).trans_eq ?_
    ring
  have hy := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ u^α*p*(K+2)*δ by positivity)
  simp only [WienerBlock.phi,WienerTilt.penalty,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
    add_zero,PressureTilt.inc] at h₉ h₁₀ ⊢
  linarith only [h₉,h₁₀,hy]

end OracleCount.Penalised.Extreme.Fast.SlopeBlockPair
