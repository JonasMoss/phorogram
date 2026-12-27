module
public import Penalised.FastRigidityBalance
import Mathlib.Tactic

/-! The comparison gives a fourth-power inequality for the square root of total absolute deviation. Absorbing it yields the squared length bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityAbsorb
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalWindow RigidityMass RigidityBalance
open scoped Classical

variable {m k d : ℕ} {G : Grid m} {z : Vec m} {M t x y : ℝ} {D E : Bins}

theorem positive (hd : piece G x y D) (h : x < y) : 0 < D.card := by
  obtain ⟨e,he,_⟩ := hd.1.covers x ⟨le_rfl,h⟩
  exact Finset.card_pos.mpr ⟨e,he⟩

theorem compare (P : Params G z k d M t) (hd : piece G x y D) (he : piece G x y E)
    (hl : x < y) (hr : y-x ≤ 2*k) (hu : ∀ e ∈ E, e.2-e.1 ∈ Icc (1:ℝ) (1+5/(k:ℝ)))
    (hb : PressureGrid.gain G (t • z) E ≤ PressureGrid.gain G (t • z) D) :
    k * squares D ≤ 3000*M^3*(1+√(deviation D)) := by
  have hD := cardinal hd hl hr
  have hE := cardinal he hl hr
  have hk := P.kpos
  have hm := P.good.scale
  obtain ⟨hu₁,hu₂⟩ := RigidityScore.upper hk he (by exact_mod_cast hE) hu
  have hh := (le_div_iff₀ hk).mp hu₁
  have hc := (abs_le.mp (RigidityBalance.cross_bound P hd (positive hd hl) hD)).2
  have hc' := (abs_le.mp (RigidityBalance.cross_bound P he (positive he hl) hE)).1
  have h₁ : √(deviation E) ≤ 5 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  rw [RigidityScore.identity z t he hl,RigidityScore.identity z t hd hl] at hb
  have h₂ : M^2 ≤ M^3 := pow_le_pow_right₀ P.threshold (by decide)
  have h₃ := one_le_pow₀ P.threshold (n := 3)
  linarith only [mul_le_mul_of_nonneg_left hb hk.le, hh, hc, hc',
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ M^3), h₂,h₃,
    mul_nonneg hk.le (RigidityScore.noise_bounds P.good he t).1,
    small_noise P hd hD, mul_le_mul_of_nonneg_left (RigidityScore.lower hd) hk.le,
    show 0 ≤ M^3 * √(deviation D) by positivity]

theorem absorb {s a : ℝ} (hm : 1 ≤ M) (ha : 0 ≤ a)
    (hs : a^4 ≤ 4*s) (hb : s ≤ 3000*M^3*(1+a)) :
    a ≤ 100*M ∧ s ≤ 303000*M^4 := by
  have h₁ : 0 < M := zero_lt_one.trans_le hm
  have h₂ : a ≤ 100*M := by
    by_contra! he
    have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he.le 3) ha
    have h₄ := mul_le_mul_of_nonneg_left (show 1 ≤ a by linarith) (by positivity : 0 ≤ M^3)
    linarith only [h₃,h₄,hs,hb,show 0 < M^3 by positivity]
  have h₃ := mul_le_mul_of_nonneg_left (show 1+a ≤ 101*M by linarith)
    (by positivity : 0 ≤ M^3)
  exact ⟨h₂,hb.trans (by linarith only [h₃])⟩

theorem conclude (P : Params G z k d M t) (hc : D.card ≤ 4*k)
    (hb : k * squares D ≤ 3000*M^3*(1+√(deviation D))) :
    deviation D ≤ 10000*M^2 ∧ k * squares D ≤ 303000*M^4 := by
  have he := (cauchy D).trans
    (mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ 4*k by exact_mod_cast hc) (sq_pos D))
  have hh : √(deviation D)^4 ≤ 4*(k * squares D) := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt (dev_pos D)]
    linarith
  obtain ⟨h,h'⟩ := absorb P.threshold (sqrt_nonneg _) hh hb
  have ht := pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rw [sq_sqrt (dev_pos D)] at ht
  exact ⟨by linarith,h'⟩

end OracleCount.Penalised.Extreme.Fast.RigidityAbsorb
