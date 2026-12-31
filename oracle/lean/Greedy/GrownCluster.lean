import Greedy.GrownTame
import StringSlope.Events
import TautString.Dense

/-!
# All bins of a sample at once

`cluster_rare`: outside an event of probability O(1/n^2), an interval with k ≥ 2 observations has
length at least a constant times (k/n) n^(-4/(k-1)). With the bound for the errors of all intervals
(`GridErr`) this gives the hypotheses of GrownTame.lean for very small least widths.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised OracleCount.TautString OracleCount.StringSlope
open OracleCount.GeneralPilot (sampleLaw)

variable {f : ℝ → ℝ} {n : ℕ}

/-- Intervals with k ≥ 2 observations are not too short. -/
def Spaced (n : ℕ) (C : ℝ) (Y : Fin n → ℝ) : Prop :=
  ∀ y z : ℝ, 0 ≤ y → y ≤ z → z ≤ 1 → ∀ k : ℕ, 2 ≤ k → k ≤ cnt Y (Icc y z) →
    (k:ℝ) * Real.exp (-(4*Real.log n/(k-1))) ≤ C * (n*(z-y))

theorem law_Icc_le {B : ℝ} (hB : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ B) {a b : ℝ}
    (hB0 : 0 ≤ B) : densLaw f (Icc a b) ≤ ENNReal.ofReal (B*(b-a)) := by
  rw [densLaw, withDensity_apply _ measurableSet_Icc]
  calc _ ≤ ∫⁻ x in Icc a b, ENNReal.ofReal B ∂volume.restrict (Ioc 0 1) := by
        rw [Measure.restrict_restrict measurableSet_Icc]
        refine setLIntegral_mono' (measurableSet_Icc.inter measurableSet_Ioc) fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal (hB x (Ioc_subset_Icc_self hx.2))
    _ ≤ ENNReal.ofReal B * volume (Icc a b) := by
        rw [setLIntegral_const]
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by rw [Real.volume_Icc, ← ENNReal.ofReal_mul hB0]

/-- The chance of k observations in one cell. -/
theorem cell_many (hf : H1Density f) {q : ℝ} (hq : 0 ≤ q) {A : Set ℝ} (hA : MeasurableSet A)
    (h : densLaw f A ≤ ENNReal.ofReal q) (n : ℕ) {k : ℕ} (hk : 0 < k) :
    iidLaw (densLaw f) n {Y | k ≤ cnt Y A} ≤ ENNReal.ofReal ((3*(n*q)/k)^k) := by
  have hprob : IsProbabilityMeasure (densLaw f) := by rw [← hf.law_ext]; exact hf.dens.prob
  have h1 := lintegral_choose (densLaw f) hA n k
  have h2 : iidLaw (densLaw f) n {Y | k ≤ cnt Y A} ≤ n.choose k * densLaw f A ^ k := by
    rw [← h1]
    calc iidLaw (densLaw f) n {Y | k ≤ cnt Y A}
        ≤ iidLaw (densLaw f) n {Y | (1:ℝ≥0∞) ≤ ((cnt Y A).choose k : ℝ≥0∞)} := by
          refine measure_mono fun Y hY => ?_
          have : 1 ≤ (cnt Y A).choose k := Nat.choose_pos hY
          change (1:ℝ≥0∞) ≤ _
          exact_mod_cast this
      _ ≤ _ := by
          have := meas_ge_le_lintegral_div (μ := iidLaw (densLaw f) n)
            (f := fun Y : Fin n → ℝ => ((cnt Y A).choose k : ℝ≥0∞)) (ε := 1) ?_ one_ne_zero
            ENNReal.one_ne_top
          · simpa using this
          · have hc : Measurable fun Y : Fin n → ℝ => cnt Y A := by
              have e : (fun Y : Fin n → ℝ => cnt Y A) = fun Y => ∑ i, A.indicator (fun _ => 1) (Y i) := by
                classical
                ext Y; simp only [TautString.cnt]; rw [Finset.card_filter]
                exact Finset.sum_congr rfl fun i _ => by simp only [indicator_apply]
              rw [e]
              exact Finset.measurable_fun_sum _ fun i _ =>
                (measurable_const.indicator hA).comp (measurable_pi_apply i)
            exact ((measurable_from_nat (f := fun j : ℕ => ((j.choose k : ℕ) : ℝ≥0∞))).comp hc).aemeasurable
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h3 : (n.choose k : ℝ) * q^k ≤ (3*(n*q)/k)^k := by
    have a1 : (n.choose k : ℝ) ≤ n^k/k.factorial := Nat.choose_le_pow_div k n
    have a2 : (k:ℝ)^k ≤ 3^k*k.factorial := by
      have := Real.pow_div_factorial_le_exp (k:ℝ) hk'.le k
      rw [div_le_iff₀ (by positivity)] at this
      refine this.trans ?_
      gcongr
      rw [← Real.exp_one_pow]
      gcongr
      exact Real.exp_one_lt_three.le
    calc _ ≤ n^k/k.factorial*q^k := by gcongr
      _ ≤ _ := by
        rw [div_pow, mul_pow, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
          (by positivity)]
        calc (n:ℝ)^k*q^k*k^k ≤ n^k*q^k*(3^k*k.factorial) := by gcongr
          _ = _ := by ring
  refine h2.trans ?_
  calc (n.choose k : ℝ≥0∞) * densLaw f A ^ k ≤ n.choose k * ENNReal.ofReal q ^ k := by gcongr
    _ = ENNReal.ofReal (n.choose k * q^k) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hq]
    _ ≤ _ := ENNReal.ofReal_le_ofReal h3

/-- **There are no small clusters of observations.** -/
theorem cluster_rare (hf : H1Density f) {B : ℝ} (hB : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ B) (hB1 : 1 ≤ B) :
    Rare f fun n => Spaced n (6*B) := by
  have hprob : IsProbabilityMeasure (densLaw f) := by rw [← hf.law_ext]; exact hf.dens.prob
  refine .of_bound (q := fun n => n*(12*B/(n:ℝ)^3)) (show (0:ℝ) ≤ 12*B by positivity) ?_
    (.of_forall fun n => by positivity) ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hn' : (0:ℝ) < n := by linarith
    have hL : 0 < Real.log n := Real.log_pos (by linarith)
    let e (k : ℕ) : ℝ := Real.exp (-(4*Real.log n/((k:ℝ)-1)))
    let a (k : ℕ) : ℝ := k*e k/(6*B*n)
    let F (k : ℕ) : Set (Fin n → ℝ) :=
      ⋃ j ∈ Finset.range (⌊1/a k⌋₊+1), {Y | k ≤ cnt Y (Icc (j*a k) (j*a k+2*a k))}
    have ha {k : ℕ} (hk : 2 ≤ k) : 0 < a k := by
      have : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      simp only [a, e]; positivity
    have hsub : {Y : Fin n → ℝ | ¬ Spaced n (6*B) Y} ⊆ ⋃ k ∈ Finset.Icc 2 n, F k := by
      intro Y hY
      simp only [Spaced, mem_ofPred_eq, not_forall, not_le] at hY
      obtain ⟨y, z, y0, hyz, z1, k, k2, hk, hlt⟩ := hY
      have hkn : k ≤ n := hk.trans (by
        classical
        simp only [TautString.cnt]
        exact (Finset.card_le_univ _).trans_eq (by simp))
      have hak := ha k2
      have h1 : z-y < a k := by
        simp only [a, e]
        rw [lt_div_iff₀ (by positivity)]; linarith
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨k2, hkn⟩, mem_iUnion₂.mpr
        ⟨⌊y/a k⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by gcongr; linarith))),
          hk.trans ?_⟩⟩
      have i1 : (⌊y/a k⌋₊:ℝ)*a k ≤ y := by
        rw [← le_div_iff₀ hak]; exact Nat.floor_le (by positivity)
      have i2 : y < ((⌊y/a k⌋₊:ℝ)+1)*a k := by
        rw [← div_lt_iff₀ hak]; exact Nat.lt_floor_add_one _
      classical
      simp only [TautString.cnt]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Icc] at hi ⊢
      constructor <;> linarith [hi.1, hi.2]
    have hF {k : ℕ} (hk : k ∈ Finset.Icc 2 n) :
        iidLaw (densLaw f) n (F k) ≤ ENNReal.ofReal (12*B/(n:ℝ)^3) := by
      obtain ⟨k2, kn⟩ := Finset.mem_Icc.mp hk
      have hak := ha k2
      have hk2 : (2:ℝ) ≤ k := by exact_mod_cast k2
      have hkn : (k:ℝ) ≤ n := by exact_mod_cast kn
      have he0 : 0 < e k := Real.exp_pos _
      have he1 : e k ≤ 1 := Real.exp_le_one_iff.mpr (by
        rw [neg_nonpos]; exact div_nonneg (by positivity) (by linarith))
      have hepow : e k^(k-1) = 1/(n:ℝ)^4 := by
        simp only [e]
        rw [← Real.exp_natCast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
          show ((k:ℝ)-1)*(-(4*Real.log n/((k:ℝ)-1))) = -((4:ℕ)*Real.log n) by
            have : (k:ℝ)-1 ≠ 0 := by linarith
            push_cast; field_simp,
          Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hn', one_div]
      have one (j : ℕ) : iidLaw (densLaw f) n {Y | k ≤ cnt Y (Icc (j*a k) (j*a k+2*a k))} ≤
          ENNReal.ofReal (e k^k) := by
        refine (cell_many hf (q := B*(2*a k)) (by positivity) measurableSet_Icc ?_ n
          (by omega)).trans (le_of_eq ?_)
        · refine (law_Icc_le hB (by linarith)).trans (le_of_eq ?_)
          congr 2; ring
        · congr 2
          simp only [a]; field_simp; norm_num
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => one j).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hak1 : a k ≤ 1 := by
        simp only [a]
        rw [div_le_one (by positivity)]
        calc k*e k ≤ n*1 := by gcongr
          _ ≤ 6*B*n := by nlinarith
      have h1 : ((⌊1/a k⌋₊+1 : ℕ):ℝ) ≤ 2/a k := by
        push_cast
        have h1 := Nat.floor_le (show 0 ≤ 1/a k by positivity)
        have h2 : 1 ≤ 1/a k := by rwa [one_le_div hak]
        have h3 : 2/a k = 1/a k + 1/a k := by ring
        linarith
      calc _ ≤ 2/a k*e k^k := by gcongr
        _ = 12*B*n/k*e k^(k-1) := by
          have : e k^k = e k^(k-1)*e k := by rw [← pow_succ]; congr 1; omega
          rw [this]; simp only [a]; field_simp; norm_num
        _ = 12*B/n^3/k := by rw [hepow]; field_simp
        _ ≤ _ := div_le_self (by positivity) (by linarith)
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun k hk => hF hk).trans ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    omega
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine le_of_eq ?_; field_simp

end GrownTree
