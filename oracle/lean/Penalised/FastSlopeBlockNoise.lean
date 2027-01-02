module
public import Penalised.FastSlopeBlockUnits
import Mathlib.Tactic

/-! Recovery of the signed height perturbation from the clock and count bounds. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockNoise
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable (s : Site f b m u y h r L Z T ε)
include s

variable (g : Good h Z f X B) (hc : (n:ℝ)*h^3 = L)
include g hc

theorem noise (hl : 0 ≤ e.1) (ht : e.2 ≤ T) (hw : 1/4 ≤ e.2-e.1) :
    let W := read b (prim f y) (h*r*u) B
    let avg := ShapeResidual.avg f (coord y h r e.1) (coord y h r e.2)
    |height X y h r e - avg - h*(b*SlopeBlockModel.shift L W e)| ≤ h*(48*√h*Z^6) ∧
    |h*(b*SlopeBlockModel.shift L W e)| ≤ h*(8*Z^4) := by
  intro W avg
  have hh := s.scale.width
  have hr := s.scale.length
  have hn := SlopeBlockUnits.count_pos s hc
  have he : e.1 < e.2 := by linarith
  have he' := (s.scale.mono y) he
  have hd := sub_pos.mpr he
  have hl' : e.1 ∈ Icc 0 T := ⟨hl,he.le.trans ht⟩
  have ht' : e.2 ∈ Icc 0 T := ⟨hl.trans he.le,ht⟩
  let d := (n:ℝ)*(coord y h r e.2 - coord y h r e.1)
  have hp : 0 < d := mul_pos hn (sub_pos.mpr he')
  have hmass : d*(height X y h r e - avg) =
      n * massErr f X (coord y h r e.1) (coord y h r e.2) := by
    unfold height avg d ShapeResidual.avg sampleHeight massErr
    rw [← sub_div,mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr he').ne']
  have hv : d*(h*(b*SlopeBlockModel.shift L W e)) =
      √(n:ℝ)*(B (frozen f u y h r e.2)-B (frozen f u y h r e.1)) := by
    rw [frozen,frozen,SlopeBlockClock.increment s.scale hc B _ hl ht'.1]
    unfold d W
    rw [length_eq,SlopeBlockModel.shift]
    field_simp
  have heq (C : ℝ) : d*(h*C) = n*h^2*r*(e.2-e.1)*C := by
    unfold d
    rw [length_eq]
    ring
  constructor
  · rw [← mul_le_mul_iff_right₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,
      hmass,hv,heq]
    exact (counts s g hl' ht' he.le).trans (SlopeBlockUnits.small_error s hc hw)
  rw [← mul_le_mul_iff_right₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,hv,heq,
    abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (wide s g hl' ht') (sqrt_nonneg _)).trans
    (SlopeBlockUnits.big_error s hc hw)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockNoise
