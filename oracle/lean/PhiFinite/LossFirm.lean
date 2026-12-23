module

public import PhiFinite.LossSq
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-! # A bridge that stays low at every second time

For the windows that are not firm in Lemma 7 of `oracle/notes/phi-law-finite.md`. The first half of
a bridge is a walk with drift up to a factor 2. Its sums at every second time are a walk with normal
steps of variance 2 (`pair_law`), and `stay_any` gives the bound for one side. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- The steps of a normal walk over two times, normalized. -/
def pairs (g : ℕ → ℝ) (l : ℕ) : ℝ := (√2)⁻¹ * twoSteps g l

theorem pairs_measurable : Measurable pairs := by
  unfold pairs twoSteps; fun_prop

theorem psum_pairs (g : ℕ → ℝ) (i : ℕ) : psum g (2*i) = √2 * psum (pairs g) i := by
  have h2 : √2 ≠ 0 := by positivity
  have h : psum (pairs g) i = (√2)⁻¹ * psum (twoSteps g) i := (Finset.mul_sum _ _ _).symm
  rw [h, psum_twoSteps, mul_inv_cancel_left₀ h2]

theorem pair_law : gaussLaw.map pairs = gaussLaw := by
  let B (l : ℕ) : Finset ℕ := {2*l, 2*l+1}
  have hB (l : ℕ) (g : ℕ → ℝ) : pairs g l = (√2)⁻¹ * setSum (B l) g := by
    simp only [pairs, twoSteps, setSum, B]
    rw [Finset.sum_pair (by omega)]
  have e : pairs = fun g l => (√2)⁻¹ * setSum (B l) g := by funext g l; exact hB l g
  have hS (A : Finset ℕ) : Measurable (setSum A) :=
    Finset.measurable_sum A fun i _ => measurable_pi_apply i
  rw [e]
  refine gauss_family (Z := fun l g => (√2)⁻¹ * setSum (B l) g) (fun l => (hS _).const_mul _)
    ?_ (fun l => ?_) fun l k => ?_
  · exact setSum_process.of_isGaussianProcess fun l =>
      ⟨{B l}, (√2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) ⟨B l, by simp⟩, fun ω => rfl⟩
  · rw [integral_const_mul, setSum_mean, mul_zero]
  · rw [covariance_const_mul_left, covariance_const_mul_right, setSum_cov, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt two_pos.le]
    split_ifs with h
    · subst h
      have : (B l).card = 2 := Finset.card_pair (by omega)
      rw [Finset.inter_self, this]; norm_num
    · have : B l ∩ B k = ∅ := by
        ext i
        simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        omega
      rw [this]; simp

/-- The paths that are at most a at the times j ≤ n with j % 2 = r. -/
def lowSet (r n : ℕ) (a : ℝ) : Set (ℕ → ℝ) := {s | ∀ j ≤ n, j % 2 = r → psum s j ≤ a}

theorem lowSet_measurable (r n : ℕ) (a : ℝ) : MeasurableSet (lowSet r n a) := by
  simp only [lowSet, ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (MeshExcess.psum_measurable j) measurable_const

/-- The walk with drift. -/
theorem free_low : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r J : ℕ) (μ a : ℝ), r < 2 → 0 ≤ a → |μ| ≤ 1 →
    ∫⁻ g, (lowSet r (r+2*J) a).indicator 1 (fun l => μ + g l) ∂gaussLaw ≤
      ENNReal.ofReal (K*(1+a)*(|μ| + 1/√((J:ℝ)+1))) := by
  obtain ⟨K, hK, h⟩ := stay_any
  refine ⟨8*K, by linarith, fun r J μ a hr ha hμ => ?_⟩
  have hK0 : 0 ≤ K := by linarith
  have h2 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have h2' : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨two_pos.le, by norm_num⟩
  have hr' : (r:ℝ) ≤ 1 := by exact_mod_cast (by omega : r ≤ 1)
  let ν := -(√2*μ)
  have hν : |ν| ≤ 2*|μ| := by
    rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_right h2' (abs_nonneg _)
  let q := |μ| + 1/√((J:ℝ)+1)
  have hq : 0 ≤ q := by positivity
  have hm : Measurable fun g : ℕ → ℝ => (lowSet r (r+2*J) a).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
      (fun l => μ + g l) :=
    (measurable_one.indicator (lowSet_measurable r (r+2*J) a)).comp (free_measurable μ)
  have key (g : ℕ → ℝ) : ∫⁻ h, (lowSet r (r+2*J) a).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
      (fun l => μ + PriceLimit.glue r (g, h) l) ∂gaussLaw ≤
      ENNReal.ofReal (2*K*q*(3 + a + (psum g r)^2)) := by
    let y := 1 + a + |psum g r|
    let U : Set (ℕ → ℝ) := {h | (fun l => -h l) ∈ Up ν y J}
    have hU : MeasurableSet U := (Up_meas ν y J).preimage (by fun_prop)
    have h1 (h' : ℕ → ℝ) : (lowSet r (r+2*J) a).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
        (fun l => μ + PriceLimit.glue r (g, h') l) ≤ U.indicator 1 (pairs h') := by
      by_cases h3 : (fun l => μ + PriceLimit.glue r (g, h') l) ∈ lowSet r (r+2*J) a
      swap
      · rw [indicator_of_notMem h3]; exact bot_le
      have h4 : pairs h' ∈ U := mem_Up.mpr fun i _ hi => by
        have h5 := h3 (r+2*i) (by omega) (by omega)
        rw [psum_drift, drift, glue_high, psum_pairs] at h5
        rw [drift_neg]
        simp only [drift]
        push_cast at h5
        have h6 : √2*(√2*μ*i + psum (pairs h') i) ≤ y := by
          have h7 : √2*(√2*μ*i) = 2*μ*i := by
            linear_combination μ*i*Real.mul_self_sqrt (two_pos.le : (0:ℝ) ≤ 2)
          have h8 : -1 ≤ μ*r := by
            have h9 : |μ*r| ≤ 1 := by
              rw [abs_mul, Nat.abs_cast]
              nlinarith [abs_nonneg μ]
            linarith [neg_abs_le (μ*r)]
          simp only [y]
          linarith [neg_abs_le (psum g r)]
        have hy : 0 ≤ y := by positivity
        have h10 : √2*μ*i + psum (pairs h') i ≤ y := by
          by_contra! h11
          nlinarith
        linarith
      rw [indicator_of_mem h3, indicator_of_mem h4]; exact le_rfl
    refine (lintegral_mono h1).trans ?_
    have h5 : ∫⁻ h', U.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (pairs h') ∂gaussLaw = gaussLaw U := by
      rw [← lintegral_map (measurable_one.indicator hU) pairs_measurable, pair_law,
        lintegral_indicator_one hU]
    rw [h5, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy : 0 ≤ y := by positivity
    refine ((SharpCount.Mesh.neg_prob (Up_meas ν y J)).trans_le (h J ν y hy)).trans ?_
    have h6 : |ν| + 1/√((J:ℝ)+1) ≤ 2*q := by
      have : 0 ≤ 1/√((J:ℝ)+1) := by positivity
      simp only [q]; linarith
    have h7 : 1 + y ≤ 3 + a + (psum g r)^2 := by
      simp only [y]
      rw [← sq_abs (psum g r)]
      nlinarith [sq_nonneg (|psum g r| - 1), abs_nonneg (psum g r)]
    calc K*(1+y)*(|ν| + 1/√((J:ℝ)+1)) ≤ K*(3 + a + (psum g r)^2)*(2*q) := by gcongr
      _ = _ := by ring
  rw [glue_mean hm r]
  refine (lintegral_mono key).trans ?_
  have i1 : Integrable (fun g : ℕ → ℝ => (psum g r)^2) gaussLaw :=
    gaussLaw_sum_sq_integrable (Finset.range r)
  have i2 : ∫ g : ℕ → ℝ, (psum g r)^2 ∂gaussLaw = r := by
    have := gaussLaw_sum_sq (Finset.range r)
    rwa [Finset.card_range] at this
  have i3 : Integrable (fun g : ℕ → ℝ => 3 + a + (psum g r)^2) gaussLaw :=
    (integrable_const _).add i1
  rw [← ofReal_integral_eq_lintegral_ofReal (i3.const_mul _)
    (ae_of_all _ fun g => by simp only [Pi.zero_apply]; positivity), integral_const_mul,
    integral_add (integrable_const _) i1, i2]
  simp only [integral_const, probReal_univ, one_smul]
  refine ENNReal.ofReal_le_ofReal ?_
  calc 2*K*q*(3 + a + r) ≤ 2*K*q*(4*(1+a)) := by gcongr; linarith
    _ = _ := by simp only [q]; ring

/-- The bridge. For n ≤ 3 the bound is more than 1. -/
theorem bridge_firm : ∃ K : ℝ, 1 ≤ K ∧ ∀ (n r : ℕ) (x a : ℝ), r < 2 → 0 ≤ a →
    ∫⁻ g, (lowSet r n a).indicator 1 (bridge n x g) ∂gaussLaw ≤
      ENNReal.ofReal (K*(1+a)*gapErr n x) := by
  obtain ⟨K, hK, h⟩ := free_low
  refine ⟨6*K, by linarith, fun n r x a hr ha => ?_⟩
  have hK0 : 0 ≤ K := by linarith
  have triv (h0 : 1 ≤ 2*gapErr n x) : ∫⁻ g, (lowSet r n a).indicator 1 (bridge n x g) ∂gaussLaw ≤
      ENNReal.ofReal (6*K*(1+a)*gapErr n x) := by
    refine (lintegral_mono (g := 1) fun g =>
      indicator_le_self' (fun _ _ => zero_le_one) _).trans ?_
    simp only [Pi.one_apply]
    rw [lintegral_one, measure_univ, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ K*(1+a) := one_le_mul_of_one_le_of_one_le hK (by linarith)
    nlinarith
  have hc : (1:ℝ) ≤ (max n 1 : ℕ) := by exact_mod_cast le_max_right n 1
  have eg : gapErr n x = 1/√(max n 1 : ℕ) + |x|/(max n 1 : ℕ) := by
    rw [gapErr, add_div, div_div, Real.mul_self_sqrt (by linarith)]
  rcases Nat.lt_or_ge n 4 with hn | hn
  · refine triv ?_
    have h1 : √((max n 1 : ℕ):ℝ) ≤ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨two_pos.le, ?_⟩
      have : ((max n 1 : ℕ):ℝ) ≤ 4 := by exact_mod_cast (by omega : max n 1 ≤ 4)
      linarith
    have h2 : 1/2 ≤ 1/√((max n 1 : ℕ):ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) h1
    have h3 : 0 ≤ |x|/((max n 1 : ℕ):ℝ) := by positivity
    rw [eg]; linarith
  rw [max_eq_left (show 1 ≤ n by omega)] at eg
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases hμ : |x/n| ≤ 1
  swap
  · refine triv ?_
    rw [abs_div, Nat.abs_cast] at hμ
    have : 0 ≤ 1/√(n:ℝ) := by positivity
    rw [eg]; linarith [not_le.mp hμ]
  let J := (n/2-r)/2
  let p := r + 2*J
  have hp : p ≤ n/2 := by simp only [p, J]; omega
  let G : (ℕ → ℝ) → ℝ≥0∞ := (lowSet r p a).indicator 1
  have hG : Measurable G := measurable_one.indicator (lowSet_measurable r p a)
  have hup : Upto (n/2) G := fun s s' hs => by
    have h1 : s ∈ lowSet r p a ↔ s' ∈ lowSet r p a :=
      forall_congr' fun j => forall_congr' fun hj => by rw [psum_congr hs (hj.trans hp)]
    by_cases h2 : s ∈ lowSet r p a
    · simp only [G]; rw [indicator_of_mem h2, indicator_of_mem (h1.mp h2)]; rfl
    · simp only [G]; rw [indicator_of_notMem h2, indicator_of_notMem (fun h3 => h2 (h1.mpr h3))]
  have hs : lowSet r n a ⊆ lowSet r p a := fun s h1 j hj => h1 j (by omega)
  have h1 (s : ℕ → ℝ) : (lowSet r n a).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) s ≤ G s :=
    indicator_le_indicator_of_subset hs (fun _ => zero_le_one) s
  refine (lintegral_mono fun g => h1 _).trans ?_
  refine (bridge_dom hG hup (by omega) (by omega) (by omega) x).trans ?_
  refine (mul_le_mul_right (h r J (x/n) a hr ha hμ) 2).trans ?_
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : 1/√((J:ℝ)+1) ≤ 3*(1/√(n:ℝ)) := by
    have h3 : (n:ℝ) ≤ 9*((J:ℝ)+1) := by exact_mod_cast (by simp only [J]; omega : n ≤ 9*(J+1))
    have h4 : √(n:ℝ) ≤ 3*√((J:ℝ)+1) := by
      refine (Real.sqrt_le_sqrt h3).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h5 : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn0
    have h6 : 0 < √((J:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    rw [mul_one_div, div_le_div_iff₀ h6 h5]; linarith
  have h3 : |x/n| + 1/√((J:ℝ)+1) ≤ 3*gapErr n x := by
    rw [eg, abs_div, Nat.abs_cast]
    have : 0 ≤ |x|/(n:ℝ) := by positivity
    linarith
  calc 2*(K*(1+a)*(|x/n| + 1/√((J:ℝ)+1))) ≤ 2*(K*(1+a)*(3*gapErr n x)) := by gcongr
    _ = _ := by ring

end OracleCount.PhiFinite
