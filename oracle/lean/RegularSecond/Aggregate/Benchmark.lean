module

public import RegularSecond.Aggregate.OracleBound

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

theorem scale_bounds (hf : UnitDensity f f') : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ᶠ n : ℕ in atTop, floorRisk f' n ≤ A * (n:ℝ)^(-(2/3):ℝ) ∧
      unitScale f f' n ≤ B * (n:ℝ)^(-(3/4):ℝ) := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  let c := (slopeEnergy f'/6) ^ (1/3:ℝ)
  let q := √(∫ x in (0:ℝ)..1, f x^2)
  have hc : 0 < c := by unfold c; positivity
  have hq : 0 ≤ q := sqrt_nonneg _
  refine ⟨3/2*c, q * √(c * (2 * √c)), by positivity, by positivity, ?_⟩
  filter_upwards [(tendsto_bestCount hA).eventually_ge_atTop 1, eventually_ge_atTop 1]
    with n hm hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let M := bestCount f' n
  have ho : Spline.Ord n M c (1/3) := ⟨by unfold M; linarith, (bestCount_eq hA n).le⟩
  have hi : Spline.Ord n (n:ℝ)⁻¹ 1 (-1) := by simp [Spline.Ord, rpow_neg_one]
  have hl : Spline.Ord n (log M) (2*√c) (1/3/2) := by
    refine ⟨Real.log_nonneg hm, ?_⟩
    have ht := Real.log_le_rpow_div ho.1 (show (0:ℝ) < 1/2 by norm_num)
    rw [← sqrt_eq_rpow] at ht
    linarith [(ho.sqrt hn0).2]
  constructor
  · have h := (((Spline.Ord.const (N := (n:ℝ)) (by norm_num : (0:ℝ) ≤ 3/2)).mul hn0 ho).mul hn0 hi).2
    rw [show (0 + 1/3 + -1:ℝ) = -(2/3) by norm_num, mul_one, ← div_eq_mul_inv] at h
    exact h
  · have h := (((Spline.Ord.const (N := (n:ℝ)) hq).mul hn0
      ((ho.mul hn0 hl).sqrt hn0)).mul hn0 hi).2
    rw [show (0 + (1/3 + 1/3/2)/2 + -1:ℝ) = -(3/4) by norm_num, mul_one, ← div_eq_mul_inv] at h
    exact h

theorem benchmark (hf : UnitDensity f f') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ k ∈ menu n, 0 < k ∧
      riskAt f n k ≤ C * (n:ℝ)^(-(2/3):ℝ) ∧
      riskAt f n k - (∫ X, least f X ∂sampleLaw f n) ≤ C * (n:ℝ)^(-(3/4):ℝ) := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  obtain ⟨A, B, ha, hb, hscale⟩ := scale_bounds hf
  obtain ⟨D, hd, hr⟩ := hf.risk_expansion
  obtain ⟨E, _, herr⟩ := error_le hA one_pos
  refine ⟨A+3*B, by positivity, ?_⟩
  filter_upwards [hscale, herr, ceil_facts hA, near_menu hA, eventually_ge_atTop 1,
    unitGain_upper noise_facts hf one_pos, small_scale hf.toUnitH1 (4 + D*E) one_pos,
    (tendsto_bestCount hA).eventually_ge_atTop 1] with n hsc he hceil hmenu hn hg hs hm
  let M := bestCount f' n
  let k := ⌈M⌉₊
  have hp : 0 < k := Nat.ceil_pos.mpr (zero_lt_one.trans_le hm)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd' := (abs_le.mp (hr n k hn hp)).2
  have he' := mul_le_mul_of_nonneg_left (he k (by rw [one_mul]; exact Nat.le_ceil _)) hd.le
  have h4 : 4 / (M*n) ≤ 4 * (√M / n) := by
    calc _ ≤ 4 / (1 * (n:ℝ)) := by gcongr
         _ = 4 * (1/(n:ℝ)) := by ring
         _ ≤ _ := by gcongr; exact Real.one_le_sqrt.mpr hm
  have hgap : smoothRisk f' n k - floorRisk f' n ≤ 4 / (M*n) := hceil.2
  have hu : riskAt f n k ≤ floorRisk f' n + unitScale f f' n := by
    unfold k M at *
    linarith only [hd', he', h4, hgap, hs]
  refine ⟨k, hmenu k hceil.1, hp, ?_, ?_⟩
  · have hpow := rpow_le_rpow_of_exponent_le hn1 (by norm_num : -(3/4:ℝ) ≤ -(2/3))
    linarith only [hu, hsc.1, hsc.2, mul_le_mul_of_nonneg_left hpow hb,
      mul_nonneg hb (by positivity : 0 ≤ (n:ℝ)^(-(2/3):ℝ))]
  · linarith only [hu, hg, hsc.2, mul_nonneg ha (by positivity : 0 ≤ (n:ℝ)^(-(3/4):ℝ))]

end OracleCount.RegularSecond.Aggregate
