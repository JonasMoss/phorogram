module
public import Penalised.FastRigidityScore
import Mathlib.Tactic

/-! Bound each scaled noise term on patches with at most 4k bins. The shift cost depends only on the square root of total absolute deviation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityBalance
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalWindow RigidityUniform RigidityMass
open scoped Classical

variable {m k d : ℕ} {G : Grid m} {z : Vec m} {M t x y : ℝ} {D : Bins}

structure Params (G : Grid m) (z : Vec m) (k d : ℕ) (M t : ℝ) : Prop where
  good : Good G z M
  large : (5:ℝ) ≤ k
  fine : G.step ≤ 1/k
  size : 4*k ≤ m
  tree : 4*k ≤ 2^d
  threshold : 1 ≤ M
  depth : (d:ℝ)+1 ≤ M^2
  pos : 0 ≤ t
  noise : k*t*√k ≤ 4

theorem Params.kpos (P : Params G z k d M t) : (0:ℝ) < k := by linarith [P.large]

theorem cardinal (hd : piece G x y D) (hl : x < y) (hr : y-x ≤ 2*k) :
    D.card ≤ 4*k := by
  exact_mod_cast (show (D.card:ℝ) ≤ 4*k by linarith [(RigidityRound.counts hd hl).1])

theorem small_noise (P : Params G z k d M t) (hd : piece G x y D) (hc : D.card ≤ 4*k) :
    k * (∑ e ∈ D, RigidityScore.noiseSq G z t e) ≤ 512*M^2 := by
  have hm := P.good.scale
  have ht := P.pos
  have hh := pow_le_pow_left₀ (show 0 ≤ k*t*√k by positivity) P.noise 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)] at hh
  have hc' : (D.card:ℝ) ≤ 4*k := by exact_mod_cast hc
  have hb := ((RigidityScore.noise_bounds P.good hd t).2).trans
    (mul_le_mul_of_nonneg_right hc' (by positivity))
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)).trans ?_
  have hw := (le_mul_of_one_le_right (sq_nonneg _) (show (1:ℝ) ≤ k by linarith [P.large])).trans hh
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg M)]

theorem root_bound (P : Params G z k d M t) (hc : D.card ≤ 4*k) :
    k * (√6*t) * √D.card ≤ 24 := by
  have ht := P.pos
  have hc' : (D.card:ℝ) ≤ 4*k := by exact_mod_cast hc
  have h : √D.card ≤ 2*√k := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    exact ⟨by positivity,by linarith⟩
  have hs : √6 ≤ 3 := sqrt_le_iff.mpr (by norm_num)
  calc
    _ ≤ k * (3*t) * (2*√k) := by gcongr
    _ ≤ 24 := by linarith only [P.noise]

theorem cross_bound (P : Params G z k d M t) (hd : piece G x y D)
    (hh : 0 < D.card) (hc : D.card ≤ 4*k) :
    |k * (√6*t * RigidityChain.total G z D)| ≤ 200*M^3*(1+√(deviation D)) := by
  have hm := P.good.scale
  have ht := P.pos
  have h := RigidityChain.bound P.good hd hh (hc.trans P.size) (hc.trans P.tree)
  rw [RigidityMass.weight,sqrt_mul (Nat.cast_nonneg _)] at h
  rw [← mul_assoc,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)*(√6*t))]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have h₁ : M ≤ M^3 := by simpa using pow_le_pow_right₀ P.threshold (by decide : 1 ≤ 3)
  have h₂ := mul_le_mul_of_nonneg_left P.depth hm
  calc
    _ = (k * (√6*t) * √D.card) * (3*M + 6*(M*(d+1))*√(deviation D)) := by ring
    _ ≤ 24 * (3*M + 6*(M*(d+1))*√(deviation D)) :=
        mul_le_mul_of_nonneg_right (root_bound P hc) (by positivity)
    _ ≤ _ := by
      have he : M*((d:ℝ)+1) ≤ M^3 := by linarith
      linarith only [h₁,hm,mul_le_mul_of_nonneg_right he (sqrt_nonneg (deviation D)),
        show 0 ≤ M^3 * √(deviation D) by positivity]

end OracleCount.Penalised.Extreme.Fast.RigidityBalance
