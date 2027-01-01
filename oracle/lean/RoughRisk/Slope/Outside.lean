module

public import RoughRisk.Slope.Example

/-! # The example is outside of bounded variation, and its limit is positive

Near 0 the density `rungs` jumps by 3/4 infinitely often, on sets of positive measure. So no change
on a null set gives a function of bounded variation. Between the steps it is a line with slope 1. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RoughRisk
open GeneralPilot hiding bias
open SharpRisk FrequencyRule JumpRisk

variable {x y : ℝ} {k : ℕ}

/-- From one ring to the next one the density changes by at least 1/4. -/
theorem rungs_jump (h1 : x ∈ Ioo ((1/2:ℝ)^(k+2)) ((1/2:ℝ)^(k+1)))
    (h2 : y ∈ Ioo ((1/2:ℝ)^(k+3)) ((1/2:ℝ)^(k+2))) : 1/4 ≤ |rungs x - rungs y| := by
  have h3 : (1/2:ℝ)^(k+1) ≤ 1/2 := by
    rw [pow_succ]; linarith [pow_le_one₀ (n := k) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  have h4 : 0 < (1/2:ℝ)^(k+3) := by positivity
  have hx0 : 0 < x := lt_trans (by positivity) h1.1
  rw [rungs_eq hx0.le (by linarith [h1.2]), rungs_eq (by linarith [h2.1]) (by linarith [h1.1, h1.2,
    h2.2]), teeth_ring h1.1 h1.2.le, teeth_ring h2.1 h2.2.le, le_abs]
  by_cases hk : Even k <;> simp [hk, Nat.even_add_one] <;>
    first | (left; linarith [h1.1, h1.2, h2.1, h2.2]) | (right; linarith [h1.1, h1.2, h2.1, h2.2])

/-- **No change on a null set gives bounded variation.** -/
theorem rungs_not_bv {g : ℝ → ℝ} (hg : g =ᵐ[unitVol] rungs) :
    ¬ BoundedVariationOn g (Icc 0 1) := by
  intro hv
  have h1 : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = rungs x := (ae_restrict_iff' measurableSet_Ioc).mp hg
  have h2 (k : ℕ) : ∃ x, x ∈ Ioo ((1/2:ℝ)^(k+2)) ((1/2:ℝ)^(k+1)) ∧ g x = rungs x := by
    have h3 : (1/2:ℝ)^(k+2) < (1/2:ℝ)^(k+1) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have h4 : ∃ᶠ x in ae volume, x ∈ Ioo ((1/2:ℝ)^(k+2)) ((1/2:ℝ)^(k+1)) := by
      rw [frequently_ae_mem_iff, Real.volume_Ioo]; simpa using h3
    obtain ⟨x, hx, hxm⟩ := (h1.and_frequently h4).exists
    exact ⟨x, hxm, hx ⟨lt_trans (by positivity) hxm.1,
      hxm.2.le.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩⟩
  choose u hu hgu using h2
  have hanti : Antitone u := antitone_nat_of_succ_le fun k => ((hu (k+1)).2.trans (hu k).1).le
  have hmem (k : ℕ) : u k ∈ Icc (0:ℝ) 1 := ⟨(lt_trans (by positivity) (hu k).1).le,
    (hu k).2.le.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (eVariationOn g (Icc 0 1)).toReal)
  have h5 := eVariationOn.sum_le (f := g) (s := Icc (0:ℝ) 1) (n := N) (u := fun i => u (N-i))
    (fun i j hij => hanti (by omega)) fun i => hmem _
  have h6 : ENNReal.ofReal (N * (1/4)) ≤ eVariationOn g (Icc 0 1) := by
    refine le_trans ?_ h5
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    conv_lhs => rw [← Finset.card_range N]
    refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
    obtain ⟨j, hj⟩ : ∃ j, N - i = j+1 := ⟨N-i-1, by have := Finset.mem_range.mp hi; omega⟩
    rw [show N - (i+1) = j by omega, hj, edist_dist, Real.dist_eq, hgu, hgu]
    exact ENNReal.ofReal_le_ofReal (rungs_jump (hu j) (hu (j+1)))
  have h7 := ENNReal.toReal_mono hv h6
  rw [ENNReal.toReal_ofReal (by positivity)] at h7
  linarith

/-- **The slope is 1 almost everywhere.** -/
theorem rungs_slope : ∀ᵐ x ∂unitVol, slope rungs x = 1 := by
  have h1 : ∀ᵐ x : ℝ, ∀ k : ℕ, x ≠ (1/2:ℝ)^k := ae_all_iff.mpr fun k => Measure.ae_ne volume _
  rw [unitVol, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h1] with x h1 hx
  obtain ⟨k, h2, h3⟩ := exists_ring hx.1 hx.2
  refine (slopeAt_of_hasDerivAt (((hasDerivAt_id x).add_const (3/4 * if Even k then 1 else 0)
    ).congr_of_eventuallyEq ?_)).slope_eq rungs_dens
  filter_upwards [Ioo_mem_nhds h2 (h3.lt_of_ne (h1 k))] with y hy
  rw [rungs_eq (lt_trans (by positivity) hy.1).le
    (hy.2.le.trans (pow_le_one₀ (by norm_num) (by norm_num))), teeth_ring hy.1 hy.2.le]
  rfl

/-- Its limit is positive. -/
theorem rungs_limit_pos : 0 < roughLimit rungs := by
  obtain ⟨V, hV⟩ := rungs_rough (p := 3/4) (by norm_num) (by norm_num)
  have hi := (slopeExists _ _ rungs_dens (hV.graded (by norm_num)).noGather).2.2
  have h1 : roughRate rungs =ᵐ[unitVol] fun x => rungs x ^ (2/3:ℝ) :=
    rungs_slope.mono fun x hx => by simp [roughRate, hx]
  refine mul_pos sharpC_pos ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  change 0 < ∫ x, roughRate rungs x ∂unitVol
  rw [integral_congr_ae h1]
  change 0 < ∫ x in Ioc (0:ℝ) 1, rungs x ^ (2/3:ℝ)
  rw [← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hi.congr h1))
    (fun x hx => Real.rpow_pos_of_pos ?_ _) zero_lt_one
  rw [rungs_eq hx.1.le hx.2.le]
  linarith [hx.1, (teeth_mem x).1]

end OracleCount.RoughRisk
