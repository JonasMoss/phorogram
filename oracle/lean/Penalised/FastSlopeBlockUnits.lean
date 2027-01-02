module
public import Penalised.FastSlopeBlockIncrements
import Mathlib.Tactic

/-! Conversion of raw count errors into height units, uniformly over the admitted widths. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockUnits
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable (s : Site f b m u y h r L Z T ε)
include s

variable (hc : (n:ℝ)*h^3 = L)
include hc

theorem count_pos : 0 < (n:ℝ) :=
  pos_of_mul_pos_left (s.scale.level.trans_eq hc.symm)
    (pow_nonneg s.scale.width.le _)

theorem size : 1 ≤ (n:ℝ)*h^2 := by
  have hl := s.level.trans_eq hc.symm
  rw [pow_succ,← mul_assoc] at hl
  exact hl.trans (mul_le_of_le_one_right (by positivity) s.small)

theorem scale : √(n:ℝ)*√h ≤ n*h^2 := by
  have hh := s.scale.width
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt hh.le]
  simpa only [mul_one] using (show (n:ℝ)*h*1 ≤ (n*h^2)^2 from
    (mul_le_mul_of_nonneg_left (s.level.trans_eq hc.symm)
      (show 0 ≤ (n:ℝ)*h by positivity)).trans_eq (by ring))

theorem below {z : ℝ} (hw : 1/4 ≤ z) :
    √(n:ℝ)*√h ≤ (n:ℝ)*h^2*r*z*4*Z := by
  have hr := s.scale.length
  have hz := zero_lt_one.trans_le s.large
  refine (scale s hc).trans ?_
  calc
    _ = n*h^2*(1*1) := by ring
    _ ≤ n*h^2*(r*Z*(4*z)) := mul_le_mul_of_nonneg_left
      (mul_le_mul s.lower (by linarith) zero_le_one (by positivity)) (by positivity)
    _ = _ := by ring

theorem small_error {z : ℝ} (hw : 1/4 ≤ z) :
    2*Z+√(n:ℝ)*(10*h*Z^5) ≤ (n:ℝ)*h^2*r*z*(48*√h*Z^6) := by
  have hh := s.scale.width
  have hz := zero_lt_one.trans_le s.large
  have h₁ : 1 ≤ √(n:ℝ)*h := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,sq_sqrt (by positivity)]
    exact size s hc
  have h₂ : Z ≤ √(n:ℝ)*h*Z^5 :=
    le_trans (le_of_eq (by rw [one_mul]))
      (mul_le_mul h₁ (le_self_pow₀ s.large (by decide : (5:ℕ) ≠ 0)) hz.le (by positivity))
  calc
    _ ≤ √(n:ℝ)*√h*(12*√h*Z^5) := by
      rw [show √(n:ℝ)*√h*(12*√h*Z^5) = 12*√(n:ℝ)*(√h)^2*Z^5 by ring,sq_sqrt hh.le]
      linarith only [h₂]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (below s hc hw) (by positivity :
      0 ≤ 12*√h*Z^5)).trans_eq (by ring)

theorem big_error {z : ℝ} (hw : 1/4 ≤ z) :
    √(n:ℝ)*(2*√h*Z^3) ≤ (n:ℝ)*h^2*r*z*(8*Z^4) := by
  have hz := zero_lt_one.trans_le s.large
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right (below s hc hw)
      (by positivity : 0 ≤ 2*Z^3)).trans_eq (by ring))

end OracleCount.Penalised.Extreme.Fast.SlopeBlockUnits
