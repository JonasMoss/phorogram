module
public import GridCounts.StableMark
import Mathlib.Tactic

/-! # Summable masses for marked short bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For tiny widths z ≤ a² multiply the mass by 1/a. Its sum
remains bounded uniformly on every finite grid. Use differences
of a bounded increasing function of √z, including the first cell.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {t a z y : ℝ}

def markBudget (t : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (j:ℝ) + ∑ i ∈ Finset.range j, log (1+markWidth t x i)

def markBoost (t a z : ℝ) := if z ≤ a^2 then markMass t z / a else markMass t z

theorem markBoost_pos (ht : 0 < t) (ha : 0 < a) (hz : 0 < z) : 0 < markBoost t a z := by
  have := markMass_pos ht hz
  unfold markBoost
  split <;> positivity

private def primitive (a z : ℝ) := √z/(1+√z) + min (√z) a / a

private theorem mass_diff (ht : 0 < t) (hy : 0 ≤ y) (hz : 0 < z) (he : z-y = 1/t^3) :
    markMass t z ≤ 8*(√z/(1+√z) - √y/(1+√y)) := by
  have hz' := sqrt_pos.mpr hz
  have hle : √y ≤ √z := sqrt_le_sqrt (by linarith only [he,show 0 < 1/t^3 by positivity])
  have h1 : (1+√z)^2 ≤ 2*(1+z) := by nlinarith [sq_sqrt hz.le,sq_nonneg (√z-1)]
  have h2 : 1+√z ≤ 2*(1+z) := by nlinarith [sq_sqrt hz.le,sq_nonneg (√z-1)]
  have h3 : (1+√z)^3 ≤ 4*(1+z)^2 :=
    calc _ = (1+√z)^2*(1+√z) := by ring
         _ ≤ (2*(1+z))*(2*(1+z)) := by gcongr
         _ = _ := by ring
  have hh : (√z+√y)*(1+√z)*(1+√z)*(1+√y) ≤ 8*√z*(1+z)^2 :=
    calc
      _ ≤ (√z+√z)*(1+√z)*(1+√z)*(1+√z) := by gcongr
      _ = 2*√z*(1+√z)^3 := by ring
      _ ≤ 2*√z*(4*(1+z)^2) := by gcongr
      _ = _ := by ring
  have hs : 1/t^3 = (√z-√y)*(√z+√y) := by
    rw [← he]; nlinarith only [sq_sqrt hz.le,sq_sqrt hy]
  unfold markMass
  rw [div_mul_eq_div_div,show (1+1/√z)/t^3 = (1+1/√z)*(1/t^3) by ring,hs]
  have hf := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hle)
  field_simp
  linarith only [hf]

private theorem boost_diff (ht : 0 < t) (ha : 0 < a) (hy : 0 ≤ y) (hz : 0 < z)
    (he : z-y = 1/t^3) :
    markBoost t a z ≤ 8*(primitive a z - primitive a y) := by
  have h := mass_diff ht hy hz he
  have hle : √y ≤ √z := sqrt_le_sqrt (by linarith only [he,show 0 < 1/t^3 by positivity])
  have hq : √z/(1+√z) - √y/(1+√y) ≤ √z-√y := by
    rw [div_sub_div _ _ (by positivity) (by positivity),div_le_iff₀ (by positivity)]
    have hd : 1 ≤ (1+√z)*(1+√y) := one_le_mul_of_one_le_of_one_le
      (by linarith [sqrt_nonneg z]) (by linarith [sqrt_nonneg y])
    linarith only [le_mul_of_one_le_right (sub_nonneg.mpr hle) hd]
  unfold markBoost primitive
  split
  · rename_i hza
    have h₀ := markMass_pos ht hz
    have hs : √z ≤ a := (sqrt_le_iff.mpr ⟨ha.le,hza⟩)
    rw [min_eq_left hs,min_eq_left (hle.trans hs)]
    have h₁ := div_le_div_of_nonneg_right (h.trans
      (mul_le_mul_of_nonneg_left hq (by norm_num))) ha.le
    rw [mul_div_assoc,sub_div] at h₁
    linarith only [h,h₀,h₁]
  · linarith only [h,div_le_div_of_nonneg_right (min_le_min_right a hle) ha.le]

theorem markBoost_sum (ht : 0 < t) (ha : 0 < a) (k : ℕ) :
    ∑ i ∈ Finset.range k, markBoost t a (((i:ℝ)+1)/t^3) ≤ 16 := by
  let f (i : ℕ) := primitive a ((i:ℝ)/t^3)
  have h (i : ℕ) : markBoost t a (((i:ℝ)+1)/t^3) ≤ 8*(f (i+1)-f i) := by
    unfold f
    rw [Nat.cast_add,Nat.cast_one]
    exact boost_diff ht ha (by positivity) (by positivity) (by ring)
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub]
  have hf : f 0 = 0 := by simp [f,primitive,min_eq_left ha.le]
  have h1 : √((k:ℝ)/t^3)/(1+√((k:ℝ)/t^3)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have h2 : min (√((k:ℝ)/t^3)) a / a ≤ 1 := (div_le_one ha).mpr (min_le_right _ _)
  rw [hf]
  unfold f primitive
  linarith only [h1,h2]

end OracleCount.GridCone
