import ShortBins.Grid
import ShortBins.Noise
import ShortBins.Pairs
import Mathlib.Tactic

/-! # An upper bound for the score of every partition

The score of a partition with bins of width at least w is at most 1/(n w) plus a sum over pairs of
observations (`gain_pairs`). The second moment of this sum grows like the square of a logarithm
(`pair_second`). -/

open MeasureTheory ProbabilityTheory Set Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace OracleCount.ShortBins
open GeneralPilot SharpRisk ClosePair

variable {n : ℕ} {f g : ℝ → ℝ} {w a b F : ℝ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

/-- 1/max(w,|d|) for distances of at most 1. -/
def pull (w d : ℝ) : ℝ := (Set.Icc (-1:ℝ) 1).indicator (fun d => 1/max w |d|) d

theorem pull_nonneg (hw : 0 < w) (d : ℝ) : 0 ≤ pull w d :=
  indicator_nonneg (fun d _ => by
    have : 0 < max w |d| := lt_max_of_lt_left hw
    positivity) _

theorem pull_le (hw : 0 < w) (d : ℝ) : pull w d ≤ 1/w := by
  unfold pull
  by_cases h : d ∈ Set.Icc (-1:ℝ) 1
  · rw [indicator_of_mem h]; exact one_div_le_one_div_of_le hw (le_max_left _ _)
  · rw [indicator_of_notMem h]; positivity

@[fun_prop] theorem pull_meas (w : ℝ) : Measurable (pull w) :=
  (measurable_const.div (measurable_const.max continuous_abs.measurable)).indicator measurableSet_Icc

theorem pull_neg (w d : ℝ) : pull w (-d) = pull w d := by
  unfold pull
  by_cases h : d ∈ Set.Icc (-1:ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem (show -d ∈ Set.Icc (-1:ℝ) 1 from
      ⟨by linarith [h.2], by linarith [h.1]⟩), abs_neg]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' : -d ∈ Set.Icc (-1:ℝ) 1 =>
      h ⟨by linarith [h'.2], by linarith [h'.1]⟩]

/-- The pull of the other observations on one. -/
def pulls (w : ℝ) (X : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j ∈ univ.erase i, pull w (X i - X j)

theorem pulls_nonneg (hw : 0 < w) (X : Fin n → ℝ) (i : Fin n) : 0 ≤ pulls w X i :=
  sum_nonneg fun _ _ => pull_nonneg hw _

theorem bin_pairs (hw : 0 < w) (h : w ≤ b - a) (h1 : b - a ≤ 1) :
    gain X (a, b) ≤ 1/(n^2*w)*pts X a b + 1/n^2*∑ i ∈ inside X a b, pulls w X i := by
  have hb : 0 < b - a := by linarith
  have key (i) (hi : i ∈ inside X a b) : ((pts X a b:ℝ)-1)*(1/(b-a)) ≤ pulls w X i := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (subset_univ (inside X a b)))
      fun _ _ _ => pull_nonneg hw _)
    have := card_nsmul_le_sum ((inside X a b).erase i) (fun j => pull w (X i - X j)) (1/(b-a))
      fun j hj => by
        have hd := inside_dist hi (mem_of_mem_erase hj)
        have h2 := abs_lt.mp hd
        rw [pull, indicator_of_mem (show X i - X j ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith, by linarith⟩)]
        exact one_div_le_one_div_of_le (lt_max_of_lt_left hw) (max_le h hd.le)
    rwa [nsmul_eq_mul, cast_card_erase_of_mem hi] at this
  have h2 := card_nsmul_le_sum _ _ _ key
  rw [nsmul_eq_mul] at h2
  change (pts X a b:ℝ)*(((pts X a b:ℝ)-1)*(1/(b-a))) ≤ _ at h2
  have h3 : gain X (a, b) = 1/(n^2*(b-a))*pts X a b + 1/n^2*((pts X a b:ℝ)*(((pts X a b:ℝ)-1)*(1/(b-a)))) := by
    simp only [gain, mass_pts]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp; ring
  rw [h3]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : (0:ℝ) < n := by exact_mod_cast hn
  gcongr

theorem Chain.gain_pairs (h : Chain w a b l) (hw : 0 < w) (h0 : 0 ≤ a) (h1 : b ≤ 1) :
    total (gain X) l ≤ 1/(n^2*w)*pts X a b + 1/n^2*∑ i ∈ inside X a b, pulls w X i := by
  induction h with
  | nil a =>
    have : inside X a a = ∅ := by
      rw [inside, filter_eq_empty_iff]; intro i _ hi; linarith [hi.1, hi.2]
    simp [pts, this]
  | @cons a r b l h t ih =>
    have hr := t.le hw.le
    have h2 := ih (by linarith) h1
    have h3 := bin_pairs (X := X) hw h (by linarith)
    obtain ⟨h4, h5⟩ := inside_split (X := X) (show a ≤ r by linarith) hr
    rw [total_cons, pts_add (X := X) (show a ≤ r by linarith) hr, h4, sum_union h5]
    linarith

/-- The sum over all pairs. -/
def pairSum (w : ℝ) (X : Fin n → ℝ) : ℝ := 1/n^2*∑ i, pulls w X i

theorem Chain.gain_top (h : Chain w 0 1 l) (hw : 0 < w) (hn : 0 < n) (X : Fin n → ℝ) :
    total (gain X) l ≤ 1/(n*w) + pairSum w X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine (h.gain_pairs hw le_rfl le_rfl).trans (add_le_add ?_ ?_)
  · have : (pts X 0 1:ℝ) ≤ n := by exact_mod_cast pts_le X 0 1
    calc _ ≤ 1/((n:ℝ)^2*w)*n := by gcongr
      _ = _ := by field_simp
  · unfold pairSum
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ (inside X 0 1)) fun _ _ _ => pulls_nonneg hw _ _

/-! ### Moments -/

/-- The logarithm in the bounds. -/
def lg (w : ℝ) : ℝ := 2*(1 + Real.log (1/w))

theorem pull_int (hw : 0 < w) (hw1 : w ≤ 1) : ∫⁻ d, ENNReal.ofReal (pull w d) ≤ ENNReal.ofReal (lg w) ∧
    ∫⁻ d, ENNReal.ofReal (pull w d^2) ≤ ENNReal.ofReal (1/w*lg w) := by
  have hhalf : ∫⁻ d in Set.Ioi (0:ℝ), ENNReal.ofReal (pull w d) ≤ ENNReal.ofReal (1 + Real.log (1/w)) := by
    have hle : ∀ d ∈ Set.Ioi (0:ℝ), ENNReal.ofReal (pull w d) ≤
        (Set.Ioc 0 w).indicator (fun _ => ENNReal.ofReal (1/w)) d +
        (Set.Ioc w 1).indicator (fun d => ENNReal.ofReal (1/d)) d := by
      intro d hd
      have hd : 0 < d := hd
      by_cases h1 : d ≤ w
      · rw [indicator_of_mem (show d ∈ Set.Ioc 0 w from ⟨hd, h1⟩)]
        exact (ENNReal.ofReal_le_ofReal (pull_le hw d)).trans (le_add_right le_rfl)
      · push Not at h1
        by_cases h2 : d ≤ 1
        · rw [indicator_of_mem (show d ∈ Set.Ioc w 1 from ⟨h1, h2⟩), pull,
            indicator_of_mem (show d ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith, h2⟩), abs_of_pos hd,
            max_eq_right h1.le]
          exact le_add_left le_rfl
        · rw [pull, indicator_of_notMem (fun h : d ∈ Set.Icc (-1:ℝ) 1 => h2 h.2)]; simp
    refine (setLIntegral_mono' measurableSet_Ioi hle).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have hm : Measurable ((Set.Ioc 0 w).indicator fun _ : ℝ => ENNReal.ofReal (1/w)) :=
      measurable_const.indicator measurableSet_Ioc
    rw [lintegral_add_left hm, lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc,
      setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity), sub_zero,
      one_div_mul_cancel hw.ne']
    have h3 : ∫⁻ d in Set.Ioc w 1, ENNReal.ofReal (1/d) = ENNReal.ofReal (Real.log (1/w)) := by
      have h4 := integral_one_div_of_pos hw one_pos
      have hi : IntervalIntegrable (fun d : ℝ => 1/d) volume w 1 := by
        refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun d hd => ?_)
        rw [uIcc_of_le hw1] at hd; exact (hw.trans_le hd.1).ne'
      rw [← h4, intervalIntegral.integral_of_le hw1, ofReal_integral_eq_lintegral_ofReal hi.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
      have := hw.trans hd.1; positivity
    rw [h3, ← ENNReal.ofReal_add zero_le_one (Real.log_nonneg (by rwa [le_div_iff₀ hw, one_mul]))]
  have h5 : ∫⁻ d in Set.Iic (0:ℝ), ENNReal.ofReal (pull w d) = ∫⁻ d in Set.Ioi (0:ℝ), ENNReal.ofReal (pull w d) := by
    have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (s := Set.Ici 0) measurableSet_Ici (pull_meas w).ennreal_ofReal
    have e2 : (Neg.neg ⁻¹' Set.Ici (0:ℝ)) = Set.Iic 0 := by ext; simp
    rw [e2] at e
    rw [setLIntegral_congr Ioi_ae_eq_Ici, ← e]
    exact lintegral_congr fun d => by rw [pull_neg]
  have h0 : 0 ≤ Real.log (1/w) := Real.log_nonneg (by rwa [le_div_iff₀ hw, one_mul])
  have h1 : ∫⁻ d, ENNReal.ofReal (pull w d) ≤ ENNReal.ofReal (lg w) := by
    rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0:ℝ))), compl_Ioi, h5]
    refine (add_le_add hhalf hhalf).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold lg; linarith)
  refine ⟨h1, ?_⟩
  calc _ ≤ ∫⁻ d, ENNReal.ofReal (1/w)*ENNReal.ofReal (pull w d) := lintegral_mono fun d => by
        rw [← ENNReal.ofReal_mul (by positivity), sq]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pull_le hw d) (pull_nonneg hw d))
    _ = ENNReal.ofReal (1/w)*∫⁻ d, ENNReal.ofReal (pull w d) :=
        lintegral_const_mul _ (pull_meas w).ennreal_ofReal
    _ ≤ ENNReal.ofReal (1/w)*ENNReal.ofReal (lg w) := by gcongr
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

section
variable [IsProbabilityMeasure (densLaw f)] (hF0 : 0 ≤ F) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F)
  (hw : 0 < w) (hw1 : w ≤ 1)
include hw hw1

theorem lg_nonneg : 0 ≤ lg w := by
  have := Real.log_nonneg (show 1 ≤ 1/w by rwa [le_div_iff₀ hw, one_mul])
  unfold lg; positivity

include hF0 hF

theorem pull_law (x : ℝ) : ∫⁻ y, ENNReal.ofReal (pull w (x-y)) ∂densLaw f ≤ ENNReal.ofReal (F*lg w) := by
  refine (law_le hF _).trans ?_
  rw [ENNReal.ofReal_mul hF0]
  gcongr
  rw [lintegral_sub_left_eq_self (fun d => ENNReal.ofReal (pull w d)) x]
  exact (pull_int hw hw1).1

theorem pull_sq_law (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (pull w (x-y)^2) ∂densLaw f ≤ ENNReal.ofReal (F*(1/w*lg w)) := by
  refine (law_le hF _).trans ?_
  rw [ENNReal.ofReal_mul hF0]
  gcongr
  rw [lintegral_sub_left_eq_self (fun d => ENNReal.ofReal (pull w d^2)) x]
  exact (pull_int hw hw1).2

theorem pulls_sq (k : Fin n) : Integrable (fun X => pulls w X k^2) (sampleLaw f n) ∧
    ∫ X, pulls w X k^2 ∂sampleLaw f n ≤ n*(F*(1/w*lg w)) + n*(n*(F*lg w*(F*lg w))) := by
  have hl := lg_nonneg hw hw1
  have h1 := sum_int' (μ := sampleLaw f n) (univ.erase k) (g := fun j X => pull w (X k - X j)^2)
    (by positivity) fun j hj => one_term (K := fun d => pull w d^2) (by fun_prop) (fun _ => sq_nonneg _)
      (by positivity) (pull_sq_law hF0 hF hw hw1) (φ := fun X => X k) (measurable_pi_apply k)
      fun X y => Function.update_of_ne (ne_of_mem_erase hj).symm _ _
  have h2 := sum_int' (μ := sampleLaw f n) (univ.erase k)
    (g := fun j X => ∑ l ∈ (univ.erase k).erase j, pull w (X k - X j) * pull w (X k - X l))
    (by positivity) fun j hj => sum_int' (μ := sampleLaw f n) ((univ.erase k).erase j)
      (g := fun l X => pull w (X k - X j) * pull w (X k - X l)) (by positivity)
      fun l hl => two_terms (pull_meas w) (pull_nonneg hw) (by positivity) (pull_law hF0 hF hw hw1)
        (φ := fun X => X k) (measurable_pi_apply k) (ne_of_mem_erase hl).symm
        (fun X y => Function.update_of_ne (ne_of_mem_erase hj).symm _ _)
        fun X y => Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hl)).symm _ _
  have e : (fun X : Fin n → ℝ => pulls w X k^2) = fun X => (∑ j ∈ univ.erase k, pull w (X k - X j)^2) +
      ∑ j ∈ univ.erase k, ∑ l ∈ (univ.erase k).erase j, pull w (X k - X j) * pull w (X k - X l) := by
    funext X
    rw [sq, pulls, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_sum_erase _ _ hj, mul_add, mul_sum, sq]
  rw [e]
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [integral_add h1.1 h2.1]; exact add_le_add h1.2 h2.2
end

theorem pulls_meas (w : ℝ) (i : Fin n) : Measurable fun X : Fin n → ℝ => pulls w X i := by
  unfold pulls; fun_prop

theorem pairSum_meas (w : ℝ) : Measurable (pairSum (n := n) w) :=
  (Finset.measurable_sum _ fun i _ => pulls_meas w i).const_mul _

theorem pairs_step (w : ℝ) (k : Fin n) (X : Fin n → ℝ) : ∑ i, pulls w X i = 2*pulls w X k +
    ∑ i ∈ univ.erase k, ∑ j ∈ (univ.erase i).erase k, pull w (X i - X j) := by
  have h (i) (hi : i ∈ univ.erase k) : pulls w X i =
      pull w (X k - X i) + ∑ j ∈ (univ.erase i).erase k, pull w (X i - X j) := by
    rw [pulls, ← add_sum_erase _ _ (mem_erase.mpr ⟨(ne_of_mem_erase hi).symm, mem_univ k⟩),
      ← pull_neg w (X i - X k), neg_sub]
  rw [← add_sum_erase _ _ (mem_univ k), sum_congr rfl h, sum_add_distrib]
  unfold pulls; ring

theorem pairs_change (hw : 0 < w) (k : Fin n) (X : Fin n → ℝ) (y : ℝ) :
    pairSum w (Function.update X k y) - pairSum w X ≤ 2/n^2*pulls w (Function.update X k y) k := by
  unfold pairSum
  rw [pairs_step w k, pairs_step w k X]
  have h : ∑ i ∈ univ.erase k, ∑ j ∈ (univ.erase i).erase k,
      pull w (Function.update X k y i - Function.update X k y j) =
      ∑ i ∈ univ.erase k, ∑ j ∈ (univ.erase i).erase k, pull w (X i - X j) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (ne_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h]
  have h1 : 0 ≤ 2/(n:ℝ)^2*pulls w X k := mul_nonneg (by positivity) (pulls_nonneg hw _ _)
  calc _ = 2/(n:ℝ)^2*pulls w (Function.update X k y) k - 2/(n:ℝ)^2*pulls w X k := by ring
    _ ≤ _ := by linarith

/-- **The second moment of the sum over all pairs.** -/
theorem pair_second (hD : Dens f g) (hF0 : 0 ≤ F) (hF : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ F)
    (hw : 0 < w) (hw1 : w ≤ 1) (hn : 0 < n) (hnw : 1 ≤ n^2*w) :
    Integrable (fun X => pairSum w X^2) (sampleLaw f n) ∧
      ∫ X, pairSum w X^2 ∂sampleLaw f n ≤ 4*(F*lg w) + 5*(F*lg w)^2 := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := lg_nonneg hw hw1
  have h1 (k : Fin n) := pulls_sq (n := n) hF0 hF hw hw1 k
  have h0 (X : Fin n → ℝ) : 0 ≤ pairSum w X :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => pulls_nonneg hw _ _)
  have hb (X : Fin n → ℝ) : |pairSum w X| ≤ 1/w := by
    rw [abs_of_nonneg (h0 X)]
    have h2 (i : Fin n) : pulls w X i ≤ n*(1/w) := by
      refine (sum_le_card_nsmul _ _ _ fun j _ => pull_le hw _).trans ?_
      rw [nsmul_eq_mul]; gcongr
      exact (card_le_univ _).trans_eq (Fintype.card_fin n)
    calc _ ≤ 1/(n:ℝ)^2*(n*(n*(1/w))) := by
          unfold pairSum; gcongr
          refine (sum_le_card_nsmul _ _ _ fun i _ => h2 i).trans_eq ?_
          rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by field_simp
  have hL : MemLp (pairSum (n := n) w) 2 (sampleLaw f n) :=
    MemLp.of_bound (pairSum_meas w).aestronglyMeasurable (1/w) (ae_of_all _ hb)
  refine ⟨hL.integrable_sq, ?_⟩
  have hm : ∫ X, pairSum w X ∂sampleLaw f n ≤ F*lg w := by
    have h3 := sum_int' (μ := sampleLaw f n) univ (g := fun i X => pulls w X i) (b := n*(F*lg w))
      (by positivity) fun i _ => sum_int' _ (by positivity) fun j hj =>
        one_term (pull_meas w) (pull_nonneg hw) (by positivity) (pull_law hF0 hF hw hw1)
        (φ := fun X => X i) (measurable_pi_apply i) fun X y => Function.update_of_ne (ne_of_mem_erase hj).symm _ _
    unfold pairSum
    rw [integral_const_mul]
    calc _ ≤ 1/(n:ℝ)^2*(n*(n*(F*lg w))) := by gcongr; exact h3.2
      _ = _ := by field_simp
  have hv := stein_sum (densLaw f) (pairSum_meas (n := n) w) hb
    (H := fun k X => 2/n^2*pulls w X k) (fun k => (pulls_meas w k).const_mul _)
    (fun k => by simp only [mul_pow]; exact (h1 k).1.const_mul _)
    (fun k X => mul_nonneg (by positivity) (pulls_nonneg hw _ _)) (pairs_change hw)
  have hv2 : variance (pairSum w) (sampleLaw f n) ≤ 4*(F*lg w) + 4*(F*lg w)^2 := by
    refine hv.trans ((sum_le_card_nsmul _ _ ((2/(n:ℝ)^2)^2*(n*(F*(1/w*lg w)) + n*(n*(F*lg w*(F*lg w)))))
      fun k _ => ?_).trans ?_)
    · simp only [mul_pow]
      rw [integral_const_mul]
      gcongr; exact (h1 k).2
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e : (n:ℝ)*((2/(n:ℝ)^2)^2*(n*(F*(1/w*lg w)) + n*(n*(F*lg w*(F*lg w))))) =
          4*(F*lg w)*(1/(n^2*w)) + 4*(F*lg w)^2*(1/n) := by field_simp; ring
      rw [e]
      have e1 : 1/((n:ℝ)^2*w) ≤ 1 := div_le_one_of_le₀ hnw (by positivity)
      have e2 : 1/(n:ℝ) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
      gcongr ?_ + ?_
      · exact mul_le_of_le_one_right (by positivity) e1
      · exact mul_le_of_le_one_right (by positivity) e2
  have hm0 : 0 ≤ ∫ X, pairSum w X ∂sampleLaw f n := integral_nonneg h0
  have e := variance_eq_sub hL
  simp only [Pi.pow_apply] at e
  have := pow_le_pow_left₀ hm0 hm 2
  linarith

end OracleCount.ShortBins
