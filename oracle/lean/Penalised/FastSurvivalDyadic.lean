module
public import Penalised.FastSurvivalPrune
import Mathlib.Tactic

/-! A dyadic cell has q test radii and each radius contains 2^J mesh increments. The second moment includes an allowance of 2q untested coarse coordinates. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalDyadic
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalPrune SurvivalCell SurvivalGrid SurvivalTail PressureGrid RefreshNormal
open scoped Classical

variable {m : ℕ} (G : Grid m) (s q J : ℕ) {M T : ℝ} (hm : 0 ≤ M)

def radius := (↑(2^J:ℕ):ℝ)*G.step
def width (i : ℕ) := (↑(2^i:ℕ):ℝ)*G.step
def steps (i : ℕ) : ℕ := 2^(J-i)

theorem exact_radius (i : Fin J) : (steps J i:ℝ)*width G i = radius G J := by
  unfold steps width radius
  rw [← mul_assoc,← Nat.cast_mul,← pow_add,Nat.sub_add_cancel i.isLt.le]

theorem width_pos (i : ℕ) : 0 < width G i := by
  have := G.pos
  unfold width
  positivity

theorem steps_pos (i : ℕ) : 0 < steps J i := by unfold steps; positivity

def row (i : Fin J) : Layer G where
  P := barrier (width_pos G i) (steps_pos J i) hm (exact_radius G J i).le
  N := q * steps J i
  x := s*G.step
  start := ⟨s,rfl⟩
  mesh := ⟨2^i.val,rfl⟩

def cell : SurvivalCell.Cell G where
  base := 2*q
  J := J
  fine := row G s q J hm

structure Budget (q J : ℕ) (M T : ℝ) : Prop where
  cells : 0 < q
  depth : (J:ℝ)+1 ≤ T
  sites : 1+log ((q:ℝ)*2^J) ≤ T
  threshold : M^2 ≤ T

def constant := 64 * factor 0 1

theorem constant_ge : 1 ≤ constant := by
  have := factor_ge_one (A := 0) (B := 1) le_rfl zero_le_one
  unfold constant
  linarith

theorem budget_one (hb : Budget q J M T) : 1 ≤ T := by linarith [hb.depth,Nat.cast_nonneg (α := ℝ) J]

include hm in
theorem uniform (hb : Budget q J M T) : factor (7*M) (7*M) ≤ constant * T := by
  have h := budget_one q J hb
  have h₁ : (1+7*M)^2 ≤ 64*T := by nlinarith [hb.threshold,sq_nonneg (M-1)]
  have h₂ := factor_ge_one (A := 0) (B := 1) le_rfl zero_le_one
  refine (factor_order (A := 7*M) (B := 7*M) (by positivity) (by positivity)).trans ?_
  rw [mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans h₂)).trans_eq (by unfold constant; ring)

theorem fits (hb : Budget q J M T) :
    Fits (cell G s q J hm) q (constant*T) (T-1) T := by
  have hq := hb.cells
  have ht := budget_one q J hb
  refine ⟨by exact_mod_cast (show 1 ≤ q from hq),one_le_mul_of_one_le_of_one_le constant_ge ht,
    sub_nonneg.mpr ht,hb.depth,by simp [cell],?_⟩
  intro i
  have hn := steps_pos J i.val
  refine ⟨by exact_mod_cast (show 1 ≤ q from hq),?_,uniform q J hm hb,?_,sub_nonneg.mpr ht⟩
  · change (↑(q*steps J i.val:ℕ):ℝ)/steps J i.val ≤ q
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]
  change log (↑(q*steps J i.val:ℕ):ℝ) ≤ T-1
  apply le_trans _ (show log ((q:ℝ)*2^J) ≤ T-1 by linarith [hb.sites])
  apply Real.log_le_log (by positivity)
  unfold steps
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)

def envelope (q T : ℝ) := 10 * constant^4 * q^2 * T^7

theorem second (hb : Budget q J M T) :
    (∫ z, SurvivalCell.total (cell G s q J hm) z ^ 2 ∂joint (Fin m)) ≤ envelope q T := by
  refine (SurvivalCell.second _ (fits G s q J hm hb)).trans_eq ?_
  unfold SurvivalCell.cap envelope
  ring

end OracleCount.Penalised.Extreme.Fast.SurvivalDyadic
