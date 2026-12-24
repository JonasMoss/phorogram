module
public import HaarRisk.HighUpper
import Mathlib.Tactic

/-! # The high-information law for empirical histograms

All constants are universal. Onset is pointwise in the density and, for
the sample statements, in the rate. The order of the limits matters. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk Budget

/-- Matching high-rate orders for mutual information and log menu size, plus
the corresponding bounds for all sufficiently large samples at each fixed rate. -/
theorem high_information :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ f : ℝ → ℝ, H1Density f →
    (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → budgetQ f ≠ ⊤ →
    ∀ᶠ r : ℝ in atTop,
      let B := sharpC * J f
      let gap := (budgetQ f).toReal^6 * (Real.log r/r)^5
      0 < gap ∧ B+c*gap ≤ D f r ∧ D f r ≤ Dmenu f r ∧ Dmenu f r ≤ B+K*gap ∧
      ∀ᶠ n : ℕ in atTop,
        (∀ R : ℝ, fits f n (widthScale n*r) R → B+c*gap ≤ R) ∧
        menuBound f n (widthScale n*r) (B+K*gap) := by
  obtain ⟨c,hc,hlo⟩ := high_converse
  obtain ⟨K,hK,hhi⟩ := sparse_budget_upper
  refine ⟨c/2^6,K*44^5,by positivity,by positivity,fun f hf hne hQ => ?_⟩
  have hq := ENNReal.toReal_pos (budgetQ_ne_zero hf hne) hQ
  have hM := (ENNReal.ofReal_lt_iff_lt_toReal (half_pos hq).le hQ).mpr (half_lt_self hq)
  have ht := rate_scale_top.atTop_div_const (by norm_num : (0:ℝ) < 44)
  filter_upwards [hlo f hf hne _ (half_pos hq) hM,ht.eventually (hhi f hf hne hQ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop 1] with r hl hu hlog hr
  have hr0 : 0 < r := by linarith
  have hp := Real.log_pos hr
  let l := r / Real.log r / 44
  have hl0 : 0 < l := by unfold l; positivity
  have hlr : l ≤ r := by
    unfold l
    exact (div_le_self (by positivity) (by norm_num)).trans (div_le_self hr0.le hlog)
  have he : 44*l*Real.log l ≤ r := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_log hl0 hlr) (by positivity : 0 ≤ 44*l)).trans_eq ?_
    unfold l
    field_simp
  let gap := (budgetQ f).toReal^6*(Real.log r/r)^5
  let B := sharpC * J f
  have hm : ∀ᶠ n : ℕ in atTop, menuBound f n (widthScale n*r) (B+K*44^5*gap) := by
    filter_upwards [hu] with n hn
    refine menu_mono hn (mul_le_mul_of_nonneg_left he (by unfold widthScale; positivity)) ?_
    change B+K*(budgetQ f).toReal^6/l^5 ≤ _
    unfold gap l
    apply le_of_eq
    field_simp
  have hmem : B+K*44^5*gap ∈ attainable (menuBound f) r := by
    intro ε hε
    filter_upwards [hm] with n hn
    exact menu_mono hn (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le)
      (by unfold widthScale; positivity)) (le_add_of_nonneg_right hε.le)
  refine ⟨by positivity,by linarith only [hl.1],(sandwich hf hr0.le).2.1,
    csInf_le (menu_lower_set hf) hmem,?_⟩
  filter_upwards [hl.2,hm] with n hn hm'
  exact ⟨fun R hR => by linarith only [hn R hR],hm'⟩

/-- Infinite Q forces both gaps to decay strictly more slowly. -/
theorem high_information_slow {f : ℝ → ℝ} (hf : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hQ : budgetQ f = ⊤) :
    Tendsto (fun r : ℝ => (D f r - sharpC*J f)/(Real.log r/r)^5) atTop atTop ∧
    Tendsto (fun r : ℝ => (Dmenu f r - sharpC*J f)/(Real.log r/r)^5) atTop atTop := by
  obtain ⟨c,hc,hlo⟩ := high_converse
  have ht : Tendsto (fun r : ℝ => (D f r - sharpC*J f)/(Real.log r/r)^5) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    obtain ⟨M,hM,hA⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (((tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).const_mul_atTop hc).eventually_ge_atTop A)).exists
    filter_upwards [hlo f hf hne M hM (by rw [hQ]; exact ENNReal.ofReal_lt_top),
      eventually_gt_atTop 1] with r hr hr1
    have hp := Real.log_pos hr1
    have hr0 : 0 < r := by linarith
    exact hA.trans ((le_div_iff₀ (by positivity)).mpr hr.1)
  refine ⟨ht,tendsto_atTop_mono' atTop ?_ ht⟩
  filter_upwards [eventually_gt_atTop 1] with r hr
  have hp := Real.log_pos hr
  have hr0 : 0 < r := by linarith
  exact div_le_div_of_nonneg_right (sub_le_sub (sandwich hf hr0.le).2.1 le_rfl) (by positivity)

end OracleCount.HaarRisk
