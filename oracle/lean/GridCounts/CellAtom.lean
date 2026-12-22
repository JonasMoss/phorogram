module

public import GridCounts.ChainSum
public import Count.Atoms
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! No count in a grid bin has probability above C / √(expected count). -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount

theorem poisson_central_le {n : ℕ} (hn : 0 < n) :
    (poissonMeasure (n:ℝ≥0)).real {n} ≤ 1/√n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Stirling.le_factorial_stirling n
  rw [poissonMeasure_real_singleton,NNReal.coe_natCast]
  have h1 : (n:ℝ)^n*exp (-n) = (n/exp 1)^n := by
    rw [div_pow,← exp_natCast_mul,mul_one,exp_neg]; rfl
  have h2 : √(n:ℝ) ≤ √(2*π*n) := by
    apply sqrt_le_sqrt
    nlinarith [two_le_pi]
  have h3 : 0 < √(n:ℝ) := sqrt_pos.mpr hn'
  have h4 : 0 < ((n:ℝ)/exp 1)^n := by positivity
  rw [div_le_div_iff₀ (by positivity) h3,mul_comm (exp (-(n:ℝ))),h1,one_mul]
  calc _ ≤ (n/exp 1)^n*√(2*π*n) := mul_le_mul_of_nonneg_left h2 h4.le
    _ ≤ _ := by rw [mul_comm]; exact h

theorem poisson_atom_sup : ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ≥0, 0 < r → ∀ k : ℕ,
    (poissonMeasure r).real {k} ≤ C/√(r:ℝ) := by
  obtain ⟨C,hC,h⟩ := poisson_atom_bounds
  refine ⟨C,hC,fun r hr k => ?_⟩
  have hr' : (0:ℝ) < r := hr
  have hs := sqrt_pos.mpr hr'
  rcases le_total 1 (r:ℝ) with h1|h1
  · let n := ⌈(r:ℝ)⌉₊
    have hn : (r:ℝ) ≤ n := Nat.le_ceil _
    have hn1 : (n:ℝ) < r+1 := Nat.ceil_lt_add_one hr'.le
    have hn0 : 0 < n := Nat.ceil_pos.mpr hr'
    refine ((h n hn0).2 r (by linarith) k).trans ?_
    calc _ ≤ C*(1/√n) := mul_le_mul_of_nonneg_left (poisson_central_le hn0) (by linarith)
      _ ≤ C*(1/√(r:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact one_div_le_one_div_of_le hs (sqrt_le_sqrt hn)
      _ = _ := by ring
  · refine measureReal_le_one.trans ?_
    rw [le_div_iff₀ hs,one_mul]
    exact (sqrt_le_one.mpr h1).trans hC

theorem gridCell_mass {G a b : ℕ} (hG : 0 < G) (hb : b ≤ G) :
    uniformTime (gridCell G a b) = ENNReal.ofReal (cdf ((b:ℝ)/G) - cdf ((a:ℝ)/G)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h0 : 0 ≤ cdf ((a:ℝ)/G) := by
    have := cdf_grid_mono G (Nat.zero_le a)
    simpa [cdf] using this
  have h1 : cdf ((b:ℝ)/G) ≤ 1 := by
    have := cdf_grid_mono G hb
    rwa [div_self hG'.ne',show cdf 1 = 1 by norm_num [cdf]] at this
  unfold gridCell uniformTime
  rw [measure_congr Ico_ae_eq_Ioc,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc h0 h1),Real.volume_Ioc]

theorem gridCell_intensity {G a b : ℕ} (hG : 0 < G) (hab : a ≤ b) :
    ((b:ℝ)-a)/(2*G) ≤ cdf ((b:ℝ)/G) - cdf ((a:ℝ)/G) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 : (a:ℝ)/G ≤ (b:ℝ)/G := div_le_div_of_nonneg_right (by exact_mod_cast hab) hG'.le
  have h0 : 0 ≤ (a:ℝ)/G := by positivity
  have e : ((b:ℝ)-a)/(2*G) = ((b:ℝ)/G-(a:ℝ)/G)/2 := by field_simp
  rw [e]
  unfold cdf
  nlinarith

theorem gridCell_atom : ∃ C : ℝ, 1 ≤ C ∧ ∀ n G a b : ℕ, 0 < n → 0 < G → a < b → b ≤ G → ∀ k : ℕ,
    (poissonSample uniformTime n) {w | countIn (gridCell G a b) w = k} ≤
      ENNReal.ofReal (C/(√((n:ℝ)/G)*√((b:ℝ)-a))) := by
  obtain ⟨C,hC,h⟩ := poisson_atom_sup
  refine ⟨2*C,by linarith,fun n G a b hn hG hab hb k => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hq : (0:ℝ) < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  have hd := gridCell_intensity hG hab.le
  set d := cdf ((b:ℝ)/G) - cdf ((a:ℝ)/G)
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have e : {w | countIn (gridCell G a b) w = k} = countIn (gridCell G a b) ⁻¹' {k} := rfl
  rw [e,← Measure.map_apply (measurable_countIn (measurableSet_gridCell G a b)) (measurableSet_singleton k),
    countIn_law uniformTime n (measurableSet_gridCell G a b),gridCell_mass hG hb]
  set r : ℝ≥0 := (n:ℝ≥0)*(ENNReal.ofReal d).toNNReal
  have hr : (r:ℝ) = n*d := by
    unfold r
    rw [NNReal.coe_mul,NNReal.coe_natCast]
    congr 1
    exact Real.coe_toNNReal _ hd0.le
  have hr0 : 0 < r := by rw [← NNReal.coe_pos,hr]; positivity
  have hsq : √((n:ℝ)/G)*√((b:ℝ)-a) ≤ 2*√(r:ℝ) := by
    rw [← sqrt_mul (by positivity),hr]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hd hn'.le
    have e : (n:ℝ)*(((b:ℝ)-a)/(2*G)) = (n:ℝ)/G*((b:ℝ)-a)/2 := by field_simp
    rw [e] at h1
    nlinarith [show 0 < (n:ℝ)/G*((b:ℝ)-a) by positivity]
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine (h r hr0 k).trans ?_
  rw [div_le_div_iff₀ (sqrt_pos.mpr (by exact_mod_cast hr0)) (by positivity)]
  nlinarith

end OracleCount
