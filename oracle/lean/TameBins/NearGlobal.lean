module

public import TameBins.NearEvents
public import Rigid.UniqueConc
public import Mathlib.Probability.CDF
import Mathlib.Tactic

/-!
# All count errors on the line, for every density

`cdf_uniform` is a uniform bound for the empirical distribution function of a density on the line, by
Hoeffding's inequality at quantiles. `global_err`: with a probability that tends to one all count
errors are `o(n^(-1/3))`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount OracleCount.LineCount
open SharpCount (cube cube_atTop cube_pow cube_nonneg cube_sq)
open FreeCuts (below below_mono)
variable {f : ℝ → ℝ} {n : ℕ}

theorem Density.cdf_diff (hf : Density f) (a b : ℝ) :
    cdf (tailLaw f) b - cdf (tailLaw f) a = ∫ x in a..b, f x := by
  have := hf.tail
  rw [cdf_eq_real, cdf_eq_real, hf.real_eq measurableSet_Iic, hf.real_eq measurableSet_Iic]
  exact intervalIntegral.integral_Iic_sub_Iic hf.integrable.integrableOn hf.integrable.integrableOn

theorem Density.cdf_cont (hf : Density f) : Continuous (cdf (tailLaw f)) := by
  have h : (cdf (tailLaw f) : ℝ → ℝ) = fun x => cdf (tailLaw f) 0 + ∫ t in (0:ℝ)..x, f t :=
    funext fun x => by rw [← hf.cdf_diff]; ring
  rw [h]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => hf.integrable.intervalIntegrable) 0)

theorem Density.real_Iio (hf : Density f) (t : ℝ) :
    (tailLaw f).real (Iio t) = cdf (tailLaw f) t := by
  have := hf.tail
  rw [cdf_eq_real, hf.real_eq measurableSet_Iic, hf.real_eq measurableSet_Iio,
    integral_Iic_eq_integral_Iio]

/-- The empirical distribution function at one place, both sides. -/
theorem below_dev (hf : Density f) (n : ℕ) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (OracleCount.sampleLaw n (tailLaw f)).real {X | ¬ (n * (cdf (tailLaw f) t - ε) < below X t ∧
      below X t < n * (cdf (tailLaw f) t + ε))} ≤ 2 * Real.exp (-2 * n * ε ^ 2) := by
  have := hf.tail
  have h1 := Rigid.hoeffding_count (tailLaw f) (measurableSet_Iio (a := t)) n hε
  have h2 := Rigid.hoeffding_count (tailLaw f) (measurableSet_Ici (a := t)) n hε
  have hc : (tailLaw f).real (Ici t) = 1 - cdf (tailLaw f) t := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, hf.real_Iio]
  simp only [Rigid.sum_Iio, hf.real_Iio] at h1
  simp only [Rigid.sum_Ici, hc] at h2
  change (OracleCount.sampleLaw n (tailLaw f)).real _ ≤ _ at h1
  change (OracleCount.sampleLaw n (tailLaw f)).real _ ≤ _ at h2
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans_eq (two_mul _).symm))
  intro X hX
  simp only [mem_ofPred_eq, not_and_or, not_lt] at hX
  rcases hX with h | h
  · right; simp only [mem_ofPred_eq]; linarith
  · left; exact h

/-- **Uniform bound for the empirical distribution function** on the line. -/
theorem cdf_uniform (hf : Density f) (n : ℕ) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (OracleCount.sampleLaw n (tailLaw f)).real {X | ¬ ∀ t,
      |(below X t : ℝ) - n * cdf (tailLaw f) t| ≤ n * (1 / N + ε)} ≤
      2 * N * Real.exp (-2 * n * ε ^ 2) := by
  have := hf.tail
  set F := cdf (tailLaw f)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmono : Monotone F := monotone_cdf _
  have hq (j : ℕ) (hj : j ∈ Finset.Ioo 0 N) : ∃ u, F u = j / N := by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 hj
    have h1' : (0 : ℝ) < j := by exact_mod_cast h1
    have h2' : (j : ℝ) < N := by exact_mod_cast h2
    refine mem_range_of_exists_le_of_exists_ge hf.cdf_cont ?_ ?_
    · obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (tailLaw f)).eventually_lt_const
        (show (0:ℝ) < j / N by positivity)).exists
      exact ⟨a, ha.le⟩
    · obtain ⟨a, ha⟩ := ((tendsto_cdf_atTop (tailLaw f)).eventually_const_lt
        (show (j:ℝ) / N < 1 by rwa [div_lt_one hN'])).exists
      exact ⟨a, ha.le⟩
  choose! u hFu using hq
  let B (j : ℕ) : Set (Fin n → ℝ) := {X | ¬ (n * (F (u j) - ε) < below X (u j) ∧
    below X (u j) < n * (F (u j) + ε))}
  have hsub : {X : Fin n → ℝ | ¬ ∀ t, |(below X t : ℝ) - n * F t| ≤ n * (1 / N + ε)} ⊆
      ⋃ j ∈ Finset.Ioo 0 N, B j := by
    intro X hX
    by_contra hne
    refine hX fun t => ?_
    simp only [B, mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hne
    have F0 : 0 ≤ F t := cdf_nonneg _ _
    have F1 : F t ≤ 1 := cdf_le_one _ _
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have i0 : 0 < 1 / (N : ℝ) := by positivity
    have key1 : (below X t : ℝ) ≤ n * (F t + 1 / N + ε) := by
      by_cases hj : ⌊N * F t⌋₊ + 1 < N
      · have hm : ⌊N * F t⌋₊ + 1 ∈ Finset.Ioo 0 N := Finset.mem_Ioo.2 ⟨by omega, hj⟩
        have e := hFu _ hm
        push_cast at e
        have a1 : F t < F (u (⌊N * F t⌋₊ + 1)) := by
          rw [e, lt_div_iff₀ hN', mul_comm]; exact Nat.lt_floor_add_one _
        have a2 : F (u (⌊N * F t⌋₊ + 1)) ≤ F t + 1 / N := by
          rw [e, add_div]; gcongr; rw [div_le_iff₀ hN', mul_comm]
          exact Nat.floor_le (by positivity)
        have a3 : t < u (⌊N * F t⌋₊ + 1) := lt_of_not_ge fun h => a1.not_ge (hmono h)
        calc (below X t : ℝ) ≤ below X (u (⌊N * F t⌋₊ + 1)) := by exact_mod_cast below_mono X a3.le
          _ ≤ n * (F (u (⌊N * F t⌋₊ + 1)) + ε) := (hne _ hm).2.le
          _ ≤ _ := by gcongr
      · have a1 : (N : ℝ) ≤ N * F t + 1 := by
          have h1 : (N : ℝ) ≤ ⌊N * F t⌋₊ + 1 := by exact_mod_cast not_lt.1 hj
          linarith [Nat.floor_le (show 0 ≤ N * F t by positivity)]
        have a2 : 1 ≤ F t + 1 / N := by
          refine le_of_mul_le_mul_left ?_ hN'
          rw [mul_add, mul_one_div_cancel hN'.ne']; linarith
        have a4 : below X t ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        calc (below X t : ℝ) ≤ n * 1 := by rw [mul_one]; exact_mod_cast a4
          _ ≤ _ := by gcongr; linarith
    have key2 : n * (F t - 1 / N - ε) ≤ below X t := by
      by_cases hj : 1 < ⌈N * F t⌉₊
      · have b0 : 0 < N * F t := Nat.ceil_pos.1 (by omega)
        have b2 : ⌈N * F t⌉₊ ≤ N := Nat.ceil_le.2 (by nlinarith)
        have hm : ⌈N * F t⌉₊ - 1 ∈ Finset.Ioo 0 N := Finset.mem_Ioo.2 ⟨by omega, by omega⟩
        have e := hFu _ hm
        rw [Nat.cast_sub hj.le, Nat.cast_one] at e
        have a1 : F (u (⌈N * F t⌉₊ - 1)) < F t := by
          rw [e, div_lt_iff₀ hN']
          linarith [Nat.ceil_lt_add_one b0.le]
        have a2 : F t - 1 / N ≤ F (u (⌈N * F t⌉₊ - 1)) := by
          rw [e, sub_div]; gcongr; rw [le_div_iff₀ hN', mul_comm]; exact Nat.le_ceil _
        have a3 : u (⌈N * F t⌉₊ - 1) < t := lt_of_not_ge fun h => a1.not_ge (hmono h)
        calc n * (F t - 1 / N - ε) ≤ n * (F (u (⌈N * F t⌉₊ - 1)) - ε) := by gcongr
          _ ≤ below X (u (⌈N * F t⌉₊ - 1)) := (hne _ hm).1.le
          _ ≤ _ := by exact_mod_cast below_mono X a3.le
      · have a1 : N * F t ≤ 1 := by
          have h1 : (⌈N * F t⌉₊ : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 hj
          exact (Nat.le_ceil _).trans h1
        have a2 : F t ≤ 1 / N := by rw [le_div_iff₀ hN']; linarith
        exact (mul_nonpos_of_nonneg_of_nonpos n0 (by linarith)).trans (Nat.cast_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith
  calc _ ≤ (OracleCount.sampleLaw n (tailLaw f)).real (⋃ j ∈ Finset.Ioo 0 N, B j) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.Ioo 0 N, (OracleCount.sampleLaw n (tailLaw f)).real (B j) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.Ioo 0 N, 2 * Real.exp (-2 * n * ε ^ 2) :=
        Finset.sum_le_sum fun j _ => below_dev hf n _ hε
    _ ≤ _ := by
        rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
        have h1 : ((N - 0 - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : N - 0 - 1 ≤ N)
        have := mul_le_mul_of_nonneg_right h1
          (show 0 ≤ 2 * Real.exp (-2 * n * ε ^ 2) by positivity)
        linarith

/-- The count error from the empirical distribution function. -/
theorem massErr_below (hf : Density f) (hn : 0 < n) (X : Fin n → ℝ) {l r : ℝ} (h : l ≤ r) :
    n * massErr f X l r = ((below X r : ℝ) - n * cdf (tailLaw f) r) -
      (below X l - n * cdf (tailLaw f) l) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [massErr, prim_diff hf.integrable, ← hf.cdf_diff, sampleMass_below X h]
  field_simp; ring

/-- **All count errors on the line** are o(n^{-1/3}). -/
theorem global_err (hf : Density f) {η : ℝ} (hη : 0 < η) :
    LWHP f fun n X => ∀ l r, l ≤ r → massErr f X l r ^ 2 ≤ η/cube n^2 := by
  have := hf.tail
  let c := √η/4
  have hc : 0 < c := by positivity
  have hc2 : (4*c)^2 = η := by simp only [c]; rw [mul_div_cancel₀ _ four_ne_zero, Real.sq_sqrt hη.le]
  have hbad : Tendsto (fun n : ℕ => 2*(n:ℝ)*Real.exp (-2*n*(c/cube n)^2)) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (cube_atTop.const_mul_atTop (show 0 < 2*c^2 by positivity))).const_mul (2/(2*c^2)^3)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [cube_atTop.eventually_gt_atTop 0] with n hT
    have e : -2*(n:ℝ)*(c/cube n)^2 = -(2*c^2*cube n) := by
      rw [← cube_pow n]; field_simp
    rw [e, ← cube_pow n]
    simp only [Function.comp]
    field_simp
  refine LWHP.of_mostly fun δ hδ => ?_
  filter_upwards [hbad.eventually_le_const hδ, eventually_gt_atTop 0,
    cube_atTop.eventually_ge_atTop 1, cube_atTop.eventually_ge_atTop (1/c)] with n h1 hn hT hTc
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT0 : 0 < cube n := by linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (OracleCount.sampleLaw n (tailLaw f)) _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((cdf_uniform hf n hn
    (show 0 ≤ c/cube n by positivity)).trans h1))
  refine measureReal_mono fun X hX hgood => hX fun l r hlr => ?_
  have g1 := hgood l
  have g2 := hgood r
  have h2 := massErr_below hf hn X hlr
  have h3 : 1/(n:ℝ) ≤ c/cube n := by
    rw [div_le_div_iff₀ hn' hT0, ← cube_pow n]
    rw [div_le_iff₀ hc] at hTc
    have : cube n ≤ cube n^2 := le_self_pow₀ hT two_ne_zero
    calc 1*cube n ≤ (cube n*c)*cube n := by gcongr
      _ = c*cube n^2 := by ring
      _ ≤ c*cube n^3 := by gcongr; norm_num
  have h4 : |massErr f X l r| ≤ 4*(c/cube n) := by
    refine le_of_mul_le_mul_left ?_ hn'
    rw [← abs_of_pos hn', ← abs_mul, abs_of_pos hn', h2]
    refine (abs_sub _ _).trans ?_
    have h5 : (n:ℝ)*(1/n + c/cube n) ≤ n*(2*(c/cube n)) := by gcongr; linarith
    linarith
  calc massErr f X l r^2 ≤ (4*(c/cube n))^2 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
    _ = _ := by rw [← hc2]; ring

end TameBins
