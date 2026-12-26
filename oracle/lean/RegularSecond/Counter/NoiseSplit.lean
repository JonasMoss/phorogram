module

public import RegularSecond.Counter.NoiseRow
public import RegularSecond.Counter.DriftDefs

/-! # Centering the empirical score for the counterexample -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Spline

variable {f v : ℝ → ℝ} {C F : ℝ} {m n J : ℕ}


/-- Difference after subtracting the deterministic trend, the common offset
and the realized loss noise. -/
def discrepancy (f : ℝ → ℝ) (J m : ℕ) (X : Fin n → ℝ) :=
  splineCrit J m X - Spline.base f (splinePilot J X) X - trend f J n m -
    (lossAt f m X - ((m:ℝ) / n + bias f (1/m) 0))

theorem cross_center (hf : UnitH1 f v) (hF : ∀ x, f x ≤ F) (hJ : 0 < J) (hm : 0 < m)
    {X : Fin n → ℝ} (hX : Inside X) :
    cross f m (fun x => splinePilot J X x - f x) -
      cross f m (fun x => hatProj J f x - f x) =
        (∑ i, rowMean (obs f) (dq J m) (X i)) / n - allMean (obs f) (dq J m) := by
  have hP : IsProbabilityMeasure (obs f) := hf.isProbability
  have hB := dq_bdd hf hF hJ hm
  have hfL : MemLp f 2 unitVol := hf.memLp.restrict _
  have hg : splinePilot J X = fun y => ∑ k, 1 / (n:ℝ) * hatKernel J (X k) y := by
    ext y; simp only [splinePilot, linPilot, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [hatKernel_symm]; ring
  have hKL (k : Fin n) : MemLp (hatKernel J (X k)) 2 unitVol := by
    rw [kernel_row]; exact hatSum_memLp J _
  have hgL : MemLp (splinePilot J X) 2 unitVol := by rw [pilot_eq]; exact hatSum_memLp J _
  have hd (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) : dev m (fun x => splinePilot J X x - f x) y =
      ∑ k, 1 / (n:ℝ) * dk J m (X k) y - dev m f y := by
    rw [dev_sub hm hgL hfL hy, hg, dev_lin hm _ _ _ hKL hy]; rfl
  have i1 (k : Fin n) : Integrable (fun x => 1 / (n:ℝ) * (f x * dk J m (X k) x)) unitVol :=
    (hfL.integrable_mul (dev_memLp hm (hKL k))).const_mul _
  have i2 : Integrable (fun x => f x * dev m f x) unitVol := hfL.integrable_mul (dev_memLp hm hfL)
  have h2 : ∫ x, f x * dev m (fun x => splinePilot J X x - f x) x ∂unitVol =
      (∑ k, rowMean (obs f) (dq J m) (X k)) / n - ∫ x, f x * dev m f x ∂unitVol := by
    rw [Finset.sum_div]
    simp only [dq_row hf (hX _)]
    have e (k : Fin n) : (∫ y, f y * dk J m (X k) y ∂unitVol) / n =
        ∫ y, 1 / (n:ℝ) * (f y * dk J m (X k) y) ∂unitVol := by rw [integral_const_mul]; ring
    simp only [e]
    rw [← integral_finsetSum _ fun k _ => i1 k,
      ← integral_sub (integrable_finsetSum _ fun k _ => i1 k) i2]
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with y hy
    rw [hd y hy, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  have hp := hatProj_memLp (J := J) hfL
  have h3 : ∫ x, f x * dev m (fun x => hatProj J f x - f x) x ∂unitVol =
      allMean (obs f) (dq J m) - ∫ x, f x * dev m f x ∂unitVol := by
    have i7 : Integrable (fun x => f x * colMean (obs f) (dq J m) x) unitVol := by
      refine (hfL.integrable_mul (dev_memLp hm hp)).congr ?_
      filter_upwards [unit_ae] with y hy
      rw [Pi.mul_apply, dq_col hf hm hy]
    rw [← hB.all_symm, obs_int hf, ← integral_sub i7 i2]
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with y hy
    rw [dev_sub hm hp hfL hy, dq_col hf hm hy]; ring
  rw [cross_eq (e := fun x => splinePilot J X x - f x) hm hfL (hgL.sub hfL), cross_eq (e := fun x => hatProj J f x - f x) hm hfL (hp.sub hfL), h2, h3]
  ring

theorem discrepancy_bound (hf : UnitH1 f v) (hF : ∀ x, f x ≤ F) (hJ : 0 < J) (hm : 0 < m)
    (hn : 0 < n) {t : ℝ} {X : Fin n → ℝ} (hX : Inside X)
    (h1 : |pairSum (core (obs f) (dq J m)) X / n ^ 2| ≤ t)
    (h2 : |(∑ i, rowMean (obs f) (dq J m) (X i)) / n - allMean (obs f) (dq J m)| ≤ t)
    (h3 : |(∑ i, gapFn f J m (X i)) / n - ∫ x, gapFn f J m x ∂obs f| ≤ t) :
    |discrepancy f J m X| ≤ 6*t + 16 * (7 * J ^ 2 / (m:ℝ)) / n := by
  have hP : IsProbabilityMeasure (obs f) := hf.isProbability
  have hQ := dq_bdd hf hF hJ hm
  let b := 7 * J ^ 2 / (m:ℝ)
  have hb3 (x : ℝ) : |diagFn f J m x| ≤ 3 * b := by
    have h1 : |dq J m x x| ≤ b := hQ.sup x x
    have h2 : |rowMean (obs f) (dq J m) x| ≤ b := hQ.row_abs x
    have h3 : |colMean (obs f) (dq J m) x| ≤ b := hQ.swap.row_abs x
    rw [diagFn, abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2,
      (abs_le.mp h2).1, (abs_le.mp h2).2, (abs_le.mp h3).1, (abs_le.mp h3).2]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : |(∑ i, diagFn f J m (X i)) / n| ≤ 3*b := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hb3 (X i)).trans ?_)
    simp [mul_comm]
  have h4 : |((∑ i, diagFn f J m (X i)) / n - ∫ x, diagFn f J m x ∂obs f) / n| ≤ 6*b/n := by
    rw [abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans ((add_le_add hs (mean_abs hb3)).trans
      (by linarith))) hn'.le
  have h5 : |(∫ x, dq J m x x ∂obs f - allMean (obs f) (dq J m)) / n| ≤ 2*b/n := by
    rw [abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      ((add_le_add (mean_abs fun x => hQ.sup x x) hQ.all_abs).trans_eq (two_mul b).symm)) hn'.le
  have h6 := cross_center hf hF hJ hm hX
  rw [discrepancy, crit_eq hf hm hX, trend, rho_split hf hF hJ hm hn hX]
  change _ ≤ 6*t + 16*b/n
  rw [abs_le]
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 h5 h6 ⊢
  constructor <;> linarith only [h6, (abs_le.mp h1).1, (abs_le.mp h1).2,
    (abs_le.mp h2).1, (abs_le.mp h2).2, (abs_le.mp h3).1, (abs_le.mp h3).2,
    (abs_le.mp h4).1, (abs_le.mp h4).2, (abs_le.mp h5).1, (abs_le.mp h5).2]

end OracleCount.RegularSecond.Counter
