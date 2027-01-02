module
public import Penalised.FastFlankMesh
import Mathlib.Tactic

/-! The cell width is within a factor two of p^(-1/6), and the test radius is between 1/(4k) and 1/(2k). See oracle/notes/response-tubes.md, Finite Gaussian score bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankScales
open Real Set Filter Topology PressureGrid PressureSlope RigidityTheorem FlankBudget SurvivalGrid SurvivalMenu FlankMesh
open scoped Classical

variable {m D L J K N : ℕ} {p : ℝ} {G : Grid m}

structure Choice (G : Grid m) (p : ℝ) (L N K J : ℕ) : Prop where
  positive : 0 < N
  grid : m = L*N*2^K
  length : (N:ℝ)*CombMesh.step (2^K) G.step = len p
  width : CombMesh.step (2^K) G.step ≤ 1*p^(-(1:ℝ)/6)
  lower : 1 ≤ 2*CombMesh.step (2^K) G.step * p^((1:ℝ)/6)
  depth : J ≤ K
  small : 2*len p * SurvivalDyadic.radius G J ≤ 1
  large : 1 ≤ 4*len p * SurvivalDyadic.radius G J

theorem choose (hp : 125 ≤ p) (hk : 1025 ≤ len p) (h : Family G p D L) :
    ∃ N K J : ℕ, Choice G p L N K J := by
  have hp' : 1 ≤ p := by linarith
  have hlo : 1 ≤ p^((1:ℝ)/6) := one_le_rpow hp' (by norm_num)
  have hhi : p^((1:ℝ)/6) ≤ len p := (rpow_le_rpow_of_exponent_le hp'
    (show (1:ℝ)/6 ≤ 1/3 by norm_num)).trans (Nat.le_ceil _)
  have h₁ : G.step ≤ 1/(2*len p) := (le_div_iff₀ (by linarith)).mpr (by linarith [h.mesh])
  have h₂ : 1/(2*len p) ≤ 1/p^((1:ℝ)/6) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  obtain ⟨K,ha,hb⟩ := pick G.pos (h₁.trans h₂)
  obtain ⟨J,hu,hv⟩ := pick G.pos h₁
  obtain ⟨N,hn,hg,hl⟩ := factor h hk (ha.trans (one_div_le_one_div_of_le zero_lt_one hlo
    |>.trans_eq (one_div_one)))
  have he : 1 ≤ 2*((2:ℝ)^K*G.step)*p^((1:ℝ)/6) := (div_le_iff₀ (by linarith)).mp hb
  have hJ : J ≤ K := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    apply le_of_mul_le_mul_right _ G.pos
    refine hu.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    linarith only [he,mul_le_mul_of_nonneg_left hhi
      (by have := G.pos; positivity : 0 ≤ 2*((2:ℝ)^K*G.step))]
  refine ⟨N,K,J,hn,hg,hl,?_,?_,hJ,?_,?_⟩
  · rw [one_mul,show -(1:ℝ)/6 = -(1/6) by ring,rpow_neg (by linarith : 0 ≤ p),← one_div]
    simpa only [CombMesh.step,Nat.cast_pow,Nat.cast_ofNat] using ha
  · simpa only [CombMesh.step,Nat.cast_pow,Nat.cast_ofNat] using he
  · unfold SurvivalDyadic.radius
    push_cast
    linarith only [(le_div_iff₀ (by linarith)).mp hu]
  unfold SurvivalDyadic.radius
  push_cast
  linarith only [(div_le_iff₀ (by linarith)).mp hv]

theorem cells (hk : 1025 ≤ len p) (hc : Choice G p L N K J) :
    (N:ℝ) * (↑(2^(K-J):ℕ):ℝ) ≤ 4*len p^2 := by
  have he : (↑(2^(K-J):ℕ):ℝ) * SurvivalDyadic.radius G J = CombMesh.step (2^K) G.step := by
    unfold SurvivalDyadic.radius CombMesh.step
    rw [← mul_assoc,← Nat.cast_mul,← pow_add,Nat.sub_add_cancel hc.depth]
  have hr : 0 < SurvivalDyadic.radius G J := by have := G.pos; unfold SurvivalDyadic.radius; positivity
  apply le_of_mul_le_mul_right _ hr
  rw [mul_assoc,he,hc.length]
  linarith only [mul_le_mul_of_nonneg_left hc.large (by linarith : 0 ≤ len p)]

theorem curvature (hp : 125 ≤ p) (hk : 1025 ≤ len p) (hc : Choice G p L N K J) :
    (p+2)*SurvivalDyadic.radius G J^3 ≤ 1 := by
  have he : p ≤ len p^3 := by
    have hp' : 0 ≤ p := by linarith
    exact (RigidityScale.cube hp').symm.trans_le
      (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _)
  have hr : 0 < SurvivalDyadic.radius G J := by have := G.pos; unfold SurvivalDyadic.radius; positivity
  have hw := pow_le_pow_left₀ (by positivity) hc.small 3
  linarith only [hw,mul_le_mul_of_nonneg_right
    (show p+2 ≤ 8*len p^3 by linarith) (pow_nonneg hr.le 3)]

end OracleCount.Penalised.Extreme.Fast.FlankScales
