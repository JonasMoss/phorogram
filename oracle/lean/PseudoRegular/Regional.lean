module

public import PseudoRegular.Chains
import Mathlib.Tactic

/-! Deterministic cost of a region with common scaled bin intensity u. -/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

def regularK : ℝ := 3 / (2 * (6:ℝ)^(1/3:ℝ))

def regional (A p : ℝ) : ℝ := regularK * A^(1/3:ℝ) * p^(2/3:ℝ)

def charge (A p u : ℝ) : ℝ := A / (12*u^2) + p*u

def bestRate (A p : ℝ) : ℝ := (A/(6*p))^(1/3:ℝ)

variable {A p u : ℝ}

theorem regularK_pos : 0 < regularK := by unfold regularK; positivity

theorem regional_nonneg (ha : 0 ≤ A) (hp : 0 ≤ p) : 0 ≤ regional A p := by
  unfold regional regularK
  positivity

theorem regional_cont : Continuous (fun z : ℝ × ℝ => regional z.1 z.2) := by
  unfold regional
  fun_prop (disch := norm_num)

theorem regional_scale (ha : 0 ≤ A) (hp : 0 ≤ p) {s : ℝ} (hs : 0 ≤ s) :
    regional (s*A) (s*p) = s * regional A p := by
  unfold regional
  rw [Real.mul_rpow hs ha, Real.mul_rpow hs hp]
  have h : s^(1/3:ℝ) * s^(2/3:ℝ) = s := by
    rw [← Real.rpow_add_of_nonneg hs (by norm_num) (by norm_num)]
    norm_num
  linear_combination regularK * A^(1/3:ℝ) * p^(2/3:ℝ) * h

theorem regional_at (a : ℝ) (hp : 0 ≤ p) :
    regional (a^2) p = regularK * (p * |a|)^(2/3:ℝ) := by
  unfold regional
  rw [Real.mul_rpow hp (abs_nonneg _), ← sq_abs a, ← Real.rpow_natCast_mul (abs_nonneg a)]
  norm_num
  ring

theorem bestRate_pos (ha : 0 < A) (hp : 0 < p) : 0 < bestRate A p := by
  unfold bestRate
  positivity

theorem bestRate_cube (ha : 0 < A) (hp : 0 < p) : 6*p*bestRate A p^3 = A := by
  unfold bestRate
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ A/(6*p))]
  norm_num
  field_simp

theorem regional_bestRate (ha : 0 < A) (hp : 0 < p) :
    regional A p = 3*p*bestRate A p/2 := by
  have h : p^(2/3:ℝ) * p^(1/3:ℝ) = p := by rw [← Real.rpow_add hp]; norm_num
  unfold regional regularK bestRate
  rw [Real.div_rpow ha.le (by positivity), Real.mul_rpow (by norm_num) hp.le]
  field_simp
  linear_combination h

/-- The excess factors into a positive multiplier and a squared rate error. -/
theorem regional_gap (ha : 0 < A) (hp : 0 < p) (hu : 0 < u) :
    charge A p u - regional A p =
      p * (u - bestRate A p)^2 * (2*u + bestRate A p) / (2*u^2) := by
  rw [regional_bestRate ha hp, charge]
  field_simp
  linear_combination -2 * bestRate_cube ha hp

theorem regional_le (ha : 0 ≤ A) (hp : 0 ≤ p) (hu : 0 < u) :
    regional A p ≤ charge A p u := by
  rcases ha.eq_or_lt with h|ha
  · subst A
    simp [regional,charge,Real.zero_rpow]
    positivity
  rcases hp.eq_or_lt with h|hp
  · subst p
    simp [regional,charge,Real.zero_rpow,show (2/3:ℝ) ≠ 0 by norm_num]
    positivity
  rw [← sub_nonneg,regional_gap ha hp hu]
  have := bestRate_pos ha hp
  positivity

theorem charge_eq_iff (ha : 0 < A) (hp : 0 < p) (hu : 0 < u) :
    charge A p u = regional A p ↔ u = bestRate A p := by
  have := bestRate_pos ha hp
  rw [← sub_eq_zero,regional_gap ha hp hu]
  simp [div_eq_zero_iff, hp.ne', hu.ne', show 2*u + bestRate A p ≠ 0 by positivity, sub_eq_zero]

theorem regional_glb (ha : 0 ≤ A) (hp : 0 ≤ p) :
    IsGLB (charge A p '' Ioi 0) (regional A p) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact regional_le ha hp hu
  intro b hb
  have h (u : ℝ) (hu : 0 < u) : b ≤ charge A p u := hb ⟨u,hu,rfl⟩
  rcases ha.eq_or_lt with he|ha
  · subst A
    have ht : Tendsto (charge 0 p) (𝓝[>] 0) (𝓝 (regional 0 p)) := by
      unfold charge
      simp only [zero_div,zero_add,regional,Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0),
        mul_zero,zero_mul]
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul p
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)
  rcases hp.eq_or_lt with he|hp
  · subst p
    have ht : Tendsto (charge A 0) atTop (𝓝 (regional A 0)) := by
      unfold charge
      simp only [zero_mul,add_zero,regional,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0),mul_zero]
      exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop
        (by norm_num : (0:ℝ) < 12))
    exact ge_of_tendsto ht ((eventually_gt_atTop 0).mono h)
  exact (h _ (bestRate_pos ha hp)).trans_eq ((charge_eq_iff ha hp (bestRate_pos ha hp)).mpr rfl)

end OracleCount.PseudoRegular
