module

public import RegularSecond.Aggregate.PhaseSpread

/-! # Joint bound in terms of the central L¹ approximation error -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline LineGap

variable {f f' : ℝ → ℝ}


def rateTerm (f f' : ℝ → ℝ) (n : ℕ) :=
  (n:ℝ)^(-(1/400):ℝ) + spreadRadius f f' n * √(log n)

private theorem normalize (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    {L : ℝ} (hL : 0 < L) :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(-(1/400):ℝ) ≤ rateTerm f f' n ∧
      scoreBound f f' n L ≤ B * rateTerm f f' n * LineGap.gapScale f' n := by
  obtain ⟨v,C,D,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  have hA := D.energy_pos
  let a := √((slopeEnergy (LineSpline.pr v) / 6) ^ (1/3:ℝ))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(2+L)/a,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,
    eventually_log_le (1/2) (by norm_num : (0:ℝ) < 1/400) one_pos,radius_le (f' := f') D]
    with n hn hl hrad
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hr := hrad.1
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  have e : a * (n:ℝ)^(-(5/6):ℝ) / √(log n) = LineGap.gapScale f' n := by
    rw [Spline.five_sixths hA (by omega),← mul_assoc,show a * a⁻¹ = 1 from mul_inv_cancel₀ ha.ne',
      one_mul,pr_count,LineSpline.count_congr hv,div_div]
    rfl
  rw [← sqrt_eq_rpow,one_mul] at hl
  have hu : (n:ℝ)^(-(1/200):ℝ) * √(log n) ≤ (n:ℝ)^(-(1/400):ℝ) := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)^(-(1/200):ℝ))).trans_eq ?_
    rw [← rpow_add hn0]; norm_num
  rw [← e,← mul_div_assoc,le_div_iff₀ (sqrt_pos.mpr (log_pos hn'))]
  unfold scoreBound rateTerm
  rw [neg_add,rpow_add hn0]
  have h1 : 2 * ((n:ℝ)^(-(1/200):ℝ) * √(log n)) + L * (spreadRadius f f' n * √(log n)) ≤
      (2+L)*((n:ℝ)^(-(1/400):ℝ) + spreadRadius f f' n * √(log n)) := by
    linarith only [hu,show 0 ≤ L * (n:ℝ)^(-(1/400):ℝ) by positivity,
      show 0 ≤ spreadRadius f f' n * √(log n) by positivity]
  field_simp
  linarith only [h1]

private theorem failure_of_score (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    {L : ℝ} (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, (sampleLaw f n).real {X | ¬ Recovers f X} ≤
      pilotTail f n (scoreBound f f' n L) + C * rateTerm f f' n := by
  obtain ⟨B,hB,hb⟩ := normalize hf hs hL
  obtain ⟨K,hK,hk⟩ := failure_rate hf
  let C := B + K*(B+1)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hb,hk] with n ⟨hr,he⟩ hu
  have := (hf.weak domain).isProbability_sample n
  have hr0 : 0 ≤ rateTerm f f' n := le_trans (by positivity) hr
  by_cases ht : B * rateTerm f f' n ≤ 1
  · refine (hu _ ⟨mul_nonneg hB.le hr0,ht⟩).trans (add_le_add ?_ ?_)
    · refine measureReal_mono ?_
      intro X hx ha
      obtain ⟨j,hj,p,heq,hw⟩ := ha
      exact hx ⟨j,hj,p,heq,fun a hmem => (hw a hmem).trans he⟩
    · unfold C
      linarith only [mul_le_mul_of_nonneg_left hr hK.le,mul_nonneg hB.le hr0]
  · refine measureReal_le_one.trans (le_add_of_nonneg_of_le measureReal_nonneg ?_)
    exact (not_le.mp ht).le.trans (mul_le_mul_of_nonneg_right
      (show B ≤ C from le_add_of_nonneg_right (by positivity)) hr0)

/-- Quantitative recovery of the unique unrestricted eight-phase winner.
Only the central L¹ spread term depends on the tail of the density. -/
theorem recovery_rate (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∃ α > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | ¬ Recovers f X} ≤
        K * ((n:ℝ)^(-α) + spreadRadius f f' n * √(log n)) := by
  obtain ⟨L,hL,β,hβ,h⟩ := pilot_polynomial hf hs
  obtain ⟨K,hK,hfai⟩ := failure_of_score hf hs hL
  obtain ⟨v,C,D,_⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  let α := min β (1/400)
  refine ⟨α,by unfold α; positivity,K+1,by positivity,?_⟩
  filter_upwards [h,hfai,radius_le (f' := f') D,eventually_ge_atTop 1] with n hn hu hr hn1
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hp : pilotTail f n (scoreBound f f' n L) ≤ (n:ℝ)^(-α) :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hn).trans
      (rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_left _ _)))
  have ht : (n:ℝ)^(-(1/400):ℝ) ≤ (n:ℝ)^(-α) :=
    rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_right _ _))
  unfold rateTerm at hu
  linarith only [hu,hp,mul_le_mul_of_nonneg_left ht hK.le,mul_nonneg hr.1 (sqrt_nonneg (log n))]

/-- The remaining mean-regret term only involves the coarse pilot tail. -/
theorem joint_coarse (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∃ α > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 0 ≤ A →
      (sampleLaw f n).real {X | ¬ Recovers f X} +
        (∫ X, selected f X - bestLoss eightGrids f X ∂sampleLaw f n) / fluctuation f' n ≤
      (1+A) * (K * ((n:ℝ)^(-α) + spreadRadius f f' n * √(log n))) +
        2 * (n:ℝ)^2 * pilotTail f n (A * fluctuation f' n) := by
  obtain ⟨α,hα,K,hK,h⟩ := recovery_rate hf hs
  refine ⟨α,hα,K,hK,?_⟩
  filter_upwards [h,mean_rate hf] with n hp hm A hA
  linarith only [hm A hA,mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+A by positivity)]

/-- Joint bound with the two pilot error probabilities left explicit.
The first tends to zero. The n² multiplier on the second comes from the
deterministic bound on the loss over the entire search menu. -/
theorem paper_bound (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∃ L > (0:ℝ), ∃ K > (0:ℝ),
      (Likely f fun n X => accurate f (scoreBound f f' n L) X) ∧
      ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 0 ≤ A →
      (sampleLaw f n).real {X | ¬ Recovers f X} +
        (∫ X, selected f X - bestLoss eightGrids f X ∂sampleLaw f n) / fluctuation f' n ≤
      (1+A) * (pilotTail f n (scoreBound f f' n L) + K * rateTerm f f' n) +
        2 * (n:ℝ)^2 * pilotTail f n (A * fluctuation f' n) := by
  obtain ⟨L,hL,h⟩ := pilot_rate hf hs
  obtain ⟨C,hC,hfai⟩ := failure_of_score hf hs hL
  refine ⟨L,hL,C,hC,h,?_⟩
  filter_upwards [hfai,mean_rate hf] with n hp hm A hA
  linarith only [hm A hA,mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+A by positivity)]

end OracleCount.RegularSecond.Aggregate.Phases
