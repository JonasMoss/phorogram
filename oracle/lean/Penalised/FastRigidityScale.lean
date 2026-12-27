module
public import Penalised.FastRigidityExtend
import Mathlib.Tactic

/-! Check the finite hypotheses at the cube-root scale, uniformly over the unit-price comparison interval. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityScale
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian PressureSlope SurvivalGrid RigidityUniform RigidityBalance
open scoped Classical

def length (p : ℝ) := ⌈p ^ ((1:ℝ)/3)⌉₊
def depth (p : ℝ) := ⌈100*log p⌉₊
def threshold (p : ℝ) := √(700*log p)

variable {p t : ℝ} {m : ℕ} {G : Grid m} {z : Vec m}

theorem cube (hp : 0 ≤ p) : (p ^ ((1:ℝ)/3))^3 = p := by
  rw [← rpow_mul_natCast hp]
  norm_num

theorem large (hp : 125 ≤ p) : (5:ℝ) ≤ length p := by
  have he : (5:ℝ) ≤ p ^ ((1:ℝ)/3) := by
    by_contra! h
    have h₁ := pow_lt_pow_left₀ h (by positivity : 0 ≤ p ^ ((1:ℝ)/3)) (by decide : 3 ≠ 0)
    rw [cube (by linarith)] at h₁
    linarith
  exact he.trans (Nat.le_ceil _)

theorem cubed (hp : 125 ≤ p) : (length p:ℝ)^3 ≤ 8*p := by
  have hp' : 1 ≤ p := by linarith
  have h₀ := one_le_rpow hp' (by norm_num : (0:ℝ) ≤ 1/3)
  have he : (length p:ℝ) ≤ 2*p ^ ((1:ℝ)/3) := by
    have h : (length p:ℝ) < p ^ ((1:ℝ)/3) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) he 3).trans_eq ?_
  rw [mul_pow,cube (by linarith)]
  norm_num

theorem noise (hp : 125 ≤ p) (ht : t ≤ pos (p-1)) :
    length p*t*√(length p) ≤ 4 := by
  have hp' : 0 < p-1 := by linarith
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (length p))) (sqrt_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,mul_pow,pos,div_pow,sq_sqrt hp'.le,sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  linarith [cubed hp]

theorem threshold_sq (hp : 2 ≤ p) : threshold p ^ 2 = 700*log p :=
  sq_sqrt (by linarith [SurvivalScale.positive hp])

theorem room (hp : 125 ≤ p) (hf : G.step ≤ 1/(length p:ℝ))
    (hh : 2*(length p:ℝ) ≤ m*G.step) : 4*length p ≤ m := by
  have hk := large hp
  have hs : G.step ≤ 1/2 := hf.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  exact_mod_cast (show 4*(length p:ℝ) ≤ m by
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)])

theorem branches (hp : 2 ≤ p) (hm : (m:ℝ) ≤ p^(40:ℝ)) : m ≤ 2^depth p := by
  have hp' : 0 < p := by linarith
  have h : 100 * log p ≤ (depth p:ℝ) := Nat.le_ceil _
  have h' : p^(40:ℝ) ≤ (2:ℝ)^depth p := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp']
    linarith [mul_le_mul_of_nonneg_left (SurvivalScale.positive (p := 2) le_rfl)
      (Nat.cast_nonneg (α := ℝ) (depth p)),SurvivalScale.positive hp]
  exact_mod_cast hm.trans h'

theorem params (hp : 125 ≤ p) (ht : t ∈ Icc (pos (p+2)) (pos (p-1)))
    (hu : aligned G 1) (hf : G.step ≤ 1/(length p:ℝ)) (hh : 2*(length p:ℝ) ≤ m*G.step)
    (hm : (m:ℝ) ≤ p^(40:ℝ)) (hz : z ∉ exceptional G (threshold p)) :
    Params G z (length p) (depth p) (threshold p) t := by
  have hp' : 2 ≤ p := by linarith
  have hl := SurvivalScale.positive hp'
  have hk := large hp
  have hn := room hp hf hh
  refine ⟨good G hu (by linarith) (sqrt_nonneg _) hz,hk,hf,hn,
    hn.trans (branches hp' hm),?_,?_,?_,noise hp ht.2⟩
  · exact (le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  · rw [threshold_sq hp']
    have he : (depth p:ℝ) < 100*log p+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  exact le_trans (by unfold pos; positivity) ht.1

end OracleCount.Penalised.Extreme.Fast.RigidityScale
