import ShortBins.Middle
import Mathlib.Tactic

/-! # The variance of the best score -/

open MeasureTheory ProbabilityTheory Set Finset
noncomputable section
namespace OracleCount.ShortBins
open GeneralPilot SharpRisk BinNumber ClosePair FrequencyRule

variable {n k : ℕ} {f g : ℝ → ℝ} {w v β σ H : ℝ} {c : (Fin n → ℝ) → Fin (k+1) → ℝ}

theorem mass_le_one (X : Fin n → ℝ) (a b : ℝ) : sampleMass X a b ≤ 1 := by
  rw [mass_pts]
  exact div_le_one_of_le₀ (by exact_mod_cast pts_le X a b) (by positivity)

theorem mass_total {c : Fin (k+1) → ℝ} (h : BinNumber.Cuts c) (X : Fin n → ℝ) :
    ∑ j : Fin k, sampleMass X (c j.castSucc) (c j.succ) ≤ 1 := by
  have e (j : Fin k) : sampleMass X (c j.castSucc) (c j.succ) = leftCDF X (c j.succ) - leftCDF X (c j.castSucc) :=
    sampleMass_eq X (h.lt j).le
  simp only [e]
  have h1 : ∀ m : ℕ, ∀ d : Fin (m+1) → ℝ, ∑ j : Fin m, (leftCDF X (d j.succ) - leftCDF X (d j.castSucc)) =
      leftCDF X (d (Fin.last m)) - leftCDF X (d 0) := by
    intro m d
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      refine (congrArg₂ (· + ·) (ih fun i => d i.castSucc) rfl).trans ?_
      simp
  rw [h1, ← sampleMass_eq X (h.mono.monotone (Fin.zero_le _))]
  exact mass_le_one _ _ _

/-- The score of a partition with bins of width at least w is at most 1/w. -/
theorem gain_le (hw : 0 < w) {c : Fin (k+1) → ℝ} (h : WideCuts w c) (X : Fin n → ℝ) :
    0 ≤ -score X (cutBins c) ∧ -score X (cutBins c) ≤ 1/w := by
  have hC := h.cuts hw
  rw [gain_cuts hC]
  refine ⟨sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hC.lt j).le), ?_⟩
  have h1 : ∑ j : Fin k, gain X (c j.castSucc, c j.succ) ≤
      ∑ j : Fin k, 1/w*sampleMass X (c j.castSucc) (c j.succ) := by
    refine sum_le_sum fun j _ => ?_
    have m0 := mass_nonneg X (c j.castSucc) (c j.succ)
    have m1 := mass_le_one X (c j.castSucc) (c j.succ)
    simp only [gain]
    calc _ ≤ sampleMass X (c j.castSucc) (c j.succ)*1/w := by
          rw [sq]
          have := h.wide j
          gcongr
      _ = _ := by ring
  refine h1.trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (mass_total hC X)

theorem minus_meas (hw : 0 < w) (hm : Measurable c) (hc : ∀ X, NearBest w σ X (c X)) :
    Measurable (minus c) := by
  have hj (j) : Measurable fun X => c X j := (measurable_pi_apply j).comp hm
  have e : minus c = fun X => ∑ j : Fin k, gain X (c X j.castSucc, c X j.succ) :=
    funext fun X => gain_cuts ((hc X).wide.cuts hw) X
  rw [e]
  exact Finset.measurable_sum _ fun j _ => ((mass_meas (hj _) (hj _)).pow_const 2).div ((hj _).sub (hj _))

theorem push_meas (hm : Measurable c) (i : Fin n) : Measurable (push c i) := by
  have hj (j) : Measurable fun X => c X j := (measurable_pi_apply j).comp hm
  refine (Finset.measurable_sum _ fun j _ => Measurable.ite ?_
    ((mass_meas (hj _) (hj _)).div ((hj _).sub (hj _))) measurable_const).const_mul _
  exact (measurableSet_le (hj _) (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) (hj _))

/-- **The variance of the best score.** The heights are at most H outside the set E. -/
theorem gain_var (hD : Dens f g) (hw : 0 < w) (hn : 0 < n) (hσ : 0 ≤ σ) (hm : Measurable c)
    (hc : ∀ X, NearBest w σ X (c X)) (hH : 0 ≤ H) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E)
    (h : ∀ X, X ∉ E → ∀ a b : ℝ, 0 ≤ a → w ≤ b - a → b ≤ 1 → sampleMass X a b/(b-a) ≤ H) :
    variance (minus c) (sampleLaw f n) ≤ 2*n*σ^2 +
      8/n*(H*(∫ X, minus c X ∂sampleLaw f n) + 1/w^2*(sampleLaw f n).real E) := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb (X) : 0 ≤ minus c X ∧ minus c X ≤ 1/w := gain_le hw (hc X).wide X
  have hQm := minus_meas hw hm hc
  have hQi : Integrable (minus c) (sampleLaw f n) := Integrable.of_bound hQm.aestronglyMeasurable (1/w)
    (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (hb X).1]; exact (hb X).2)
  let G (X : Fin n → ℝ) : ℝ := 8/n*(H*minus c X + 1/w^2*E.indicator 1 X)
  have hcase (X : Fin n → ℝ) : 2*∑ i, push c i X^2 ≤ G X := by
    have hp : 0 ≤ minus c X := (hb X).1
    by_cases hX : X ∈ E
    · have h1 := push_sum hw hn hc X (H := 1/w) fun j => by
        have := (hc X).wide.wide j
        have m0 := mass_nonneg X (c X j.castSucc) (c X j.succ)
        have m1 := mass_le_one X (c X j.castSucc) (c X j.succ)
        gcongr
      have h2 : 1/w*minus c X ≤ 1/w^2 := by
        have := mul_le_mul_of_nonneg_left (hb X).2 (show 0 ≤ 1/w by positivity)
        refine this.trans_eq (by ring)
      simp only [G, indicator_of_mem hX, Pi.one_apply, mul_one]
      have h3 : 0 ≤ H*minus c X := mul_nonneg hH hp
      calc _ ≤ 2*(4/n*(1/w*minus c X)) := by gcongr
        _ ≤ 2*(4/n*(H*minus c X + 1/w^2)) := by gcongr; linarith
        _ = _ := by ring
    · have h1 := push_sum hw hn hc X (H := H) fun j =>
        h X hX _ _ (((hc X).wide.cuts hw).mem _).1 ((hc X).wide.wide j) (((hc X).wide.cuts hw).mem _).2
      simp only [G, indicator_of_notMem hX, mul_zero, add_zero]
      calc _ ≤ 2*(4/n*(H*minus c X)) := by gcongr
        _ = _ := by ring
  have hEi : Integrable (E.indicator (1 : (Fin n → ℝ) → ℝ)) (sampleLaw f n) :=
    (integrable_const (1:ℝ)).indicator hE
  have hGi : Integrable G (sampleLaw f n) :=
    ((hQi.const_mul H).add (hEi.const_mul _)).const_mul _
  have hGe : ∫ X, G X ∂sampleLaw f n =
      8/n*(H*(∫ X, minus c X ∂sampleLaw f n) + 1/w^2*(sampleLaw f n).real E) := by
    simp only [G]
    rw [integral_const_mul, integral_add (hQi.const_mul H)
      (hEi.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator_one hE]
  have h0 (i : Fin n) (X) : 0 ≤ push c i X := push_nonneg hw hc i X
  have hpi (i : Fin n) : Integrable (fun X => push c i X^2) (sampleLaw f n) := by
    refine hGi.mono' ((push_meas hm i).pow_const 2).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have := single_le_sum (f := fun i => push c i X^2) (fun i _ => sq_nonneg _) (mem_univ i)
    have h2 : 0 ≤ ∑ i, push c i X^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith [hcase X]
  have hle (i : Fin n) (X) : (σ + push c i X)^2 ≤ 2*σ^2 + 2*push c i X^2 := by
    nlinarith [sq_nonneg (σ - push c i X)]
  have hi2 (i : Fin n) : Integrable (fun X => 2*σ^2 + 2*push c i X^2) (sampleLaw f n) :=
    (integrable_const _).add ((hpi i).const_mul 2)
  have hi3 (i : Fin n) : Integrable (fun X => (σ + push c i X)^2) (sampleLaw f n) :=
    (hi2 i).mono' (((push_meas hm i).const_add σ).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle i X)
  refine (stein_sum (densLaw f) hQm (M := 1/w) (fun X => by
    rw [abs_of_nonneg (hb X).1]; exact (hb X).2) (H := fun i X => σ + push c i X)
    (fun i => (push_meas hm i).const_add σ) hi3 (fun i X => add_nonneg hσ (h0 i X))
    (push_step hw hc)).trans ?_
  calc _ ≤ ∑ i : Fin n, ∫ X, (2*σ^2 + 2*push c i X^2) ∂sampleLaw f n :=
        sum_le_sum fun i _ => integral_mono (hi3 i) (hi2 i) (hle i)
    _ = 2*n*σ^2 + ∫ X, 2*∑ i, push c i X^2 ∂sampleLaw f n := by
        have e (i : Fin n) : ∫ X, (2*σ^2 + 2*push c i X^2) ∂sampleLaw f n =
            2*σ^2 + 2*∫ X, push c i X^2 ∂sampleLaw f n := by
          rw [integral_add (integrable_const _) ((hpi i).const_mul 2), integral_const, integral_const_mul]; simp
        simp only [e]
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const_mul,
          integral_finsetSum _ fun i _ => hpi i, ← mul_sum]; ring
    _ ≤ _ := by
        rw [← hGe]
        exact add_le_add le_rfl (integral_mono ((integrable_finsetSum _ fun i _ => hpi i).const_mul 2)
          hGi hcase)

end OracleCount.ShortBins
