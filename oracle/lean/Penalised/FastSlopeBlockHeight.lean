module
public import Penalised.FastSlopeBlockNoise
import Mathlib.Tactic

/-! Simultaneous linearization of every regular sample height on the slope block. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockHeight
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

def reach (Z : ℝ) := 64*Z^6
def precision (h Z ε : ℝ) := ε+52*√h*Z^6

omit g hc in
theorem averages (hl : 0 ≤ e.1) (ht : e.2 ≤ T) (he : e.1 < e.2) :
    let a := ShapeResidual.avg f (coord y h r e.1) (coord y h r e.2)
    |a-u| ≤ h*Z^4 ∧ |a-u-h*(b*√6*((e.1+e.2)/2))| ≤ h*ε := by
  have hz (x : ℝ) (hx : x ∈ Icc (coord y h r e.1) (coord y h r e.2)) :
      x ∈ Icc y (coord y h r T) :=
    ⟨(s.inside (show e.1 ∈ Icc 0 T from ⟨hl,he.le.trans ht⟩)).1.trans hx.1,
      hx.2.trans ((s.scale.mono y).monotone ht)⟩
  have hh := s.scale.mono y he
  constructor
  · have ha := ShapeLinear.average (D := 0) (y := y) (v := u) s.cont hh
      (fun x hx => by simpa only [zero_mul,sub_zero] using s.near x (hz x hx))
    simpa only [ShapeLinear.slopeMean,zero_mul,zero_div,sub_zero] using ha
  have ha := ShapeLinear.average s.cont hh (fun x hx => s.linear x (hz x hx))
  rwa [show ShapeLinear.slopeMean m y (coord y h r e.1) (coord y h r e.2) =
    h*(b*√6*((e.1+e.2)/2)) by rw [← s.derivative,ShapeLinear.slopeMean,coord,coord]; ring] at ha

theorem raw (hl : 0 ≤ e.1) (ht : e.2 ≤ T) (hw : 1/4 ≤ e.2-e.1) :
    let W := read b (prim f y) (h*r*u) B
    |height X y h r e - u| ≤ h*(57*Z^6) ∧
    |height X y h r e - u - h*SlopeBlockModel.target b L W e| ≤ h*(ε+48*√h*Z^6) := by
  obtain ⟨ha,hb⟩ := averages s hl ht (by linarith : e.1 < e.2)
  obtain ⟨hd,he⟩ := SlopeBlockNoise.noise s g hc hl ht hw
  intro W
  have hh := s.scale.width
  have hz := zero_lt_one.trans_le s.large
  have hu : h*Z^4 ≤ h*Z^6 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.large (by decide)) hh.le
  have hv : h*(48*√h*Z^6) ≤ h*(48*Z^6) := by
    have hv : √h ≤ 1 := by simpa using sqrt_le_sqrt s.small
    gcongr
    exact mul_le_of_le_one_right (by norm_num) hv
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hd,abs_le.mp he,hu,hv]
  unfold SlopeBlockModel.target W
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hd,abs_le.mp hb]

end OracleCount.Penalised.Extreme.Fast.SlopeBlockHeight
