module
public import HaarRisk.HighPrice
public import HaarRisk.Coarsen
public import HaarRisk.HighTest
import Mathlib.Tactic

/-! The logarithmic converse. Charge only bins beginning above a regular
density threshold. Uniform continuity discards only boundedly many bins. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk AlmostSure Budget
variable {f : ℝ → ℝ}

theorem rate_scale_top : Tendsto (fun r : ℝ => r / Real.log r) atTop atTop := by
  have h : Tendsto (fun r : ℝ => Real.log r / r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero,?_⟩
    filter_upwards [eventually_gt_atTop 1] with r hr
    exact div_pos (Real.log_pos hr) (by linarith)
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h

private theorem dense_bins (hf : H1Density f) {d : ℝ} (hd : 0 < d) :
    ∃ D : ℝ, 0 < D ∧ ∀ Q : Bins, FreePartition Q →
    ∃ L : Bins, L ⊆ Q ∧ (∀ e ∈ L, ∀ x ∈ Icc e.1 e.2, d/2 ≤ f x) ∧
      ((Q.filter fun e => d ≤ ext f e.1).card : ℝ) ≤ L.card + D := by
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) 1)
      hf.dens.cont.continuousOn) (d/2) (by positivity)
  refine ⟨1/ρ,by positivity,fun Q hQ => ?_⟩
  let T := Q.filter fun e => d ≤ ext f e.1
  let L := T.filter fun e => e.2-e.1 < ρ
  let U := T.filter fun e => ¬ e.2-e.1 < ρ
  have ht : T ⊆ Q := Finset.filter_subset _ _
  refine ⟨L,(Finset.filter_subset _ _).trans ht,?_,?_⟩
  · intro e he x hx
    obtain ⟨he',hw⟩ := Finset.mem_filter.mp he
    obtain ⟨ha,hab,hb⟩ := hQ.proper e (ht he')
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨ha.trans hx.1,hx.2.trans hb⟩
    have hv := h e.1 ⟨ha,hab.le.trans hb⟩ x hx'
      (by rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2])
    rw [Real.dist_eq,ext_eq hx'] at hv
    linarith [(abs_lt.mp hv).2,(Finset.mem_filter.mp he').2]
  · have h1 := (hQ.integrate (n := 0) (fun _ => 0) (fun _ _ => 1) fun _ => continuous_const).2
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
    have hu : (U.card:ℝ)*ρ ≤ 1 := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      refine (Finset.sum_le_sum (s := U) (f := fun _ => ρ) (g := fun e : ℝ × ℝ => e.2-e.1)
        (fun e he => not_lt.mp (Finset.mem_filter.mp he).2)).trans ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans ht)
        (fun e he _ => sub_nonneg.mpr (hQ.proper e he).2.1.le)).trans_eq h1.symm
    have hc : (L.card:ℝ) + U.card = T.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := T) (fun e : ℝ × ℝ => e.2-e.1 < ρ)
    change (T.card:ℝ) ≤ _
    linarith [(le_div_iff₀ hρ).mpr hu]

private theorem logarithmic_sets (hf : H1Density f) {C d A : ℝ}
    (hC : 0 ≤ C) (hd : 0 < d) (hA : 0 < A)
    (hzero : ∀ ξ : ℝ, 0 < ξ → Sure f fun n X => ∀ B, FreePartition B →
      (C-ξ)*widthScale n ≤ n*lossOf f X B)
    (hprice : ∀ s : ℝ, 0 < s → s ≤ d → ∀ ξ : ℝ, 0 < ξ →
      Sure f fun n X => ∀ B, FreePartition B →
        (C+A*s^(5/6:ℝ)-ξ)*widthScale n ≤ n*lossOf f X B +
          s*(B.filter fun e => d ≤ ext f e.1).card) :
    ∀ᶠ r : ℝ in atTop, GoodSets f r C ((A/4)^6/64^5 * (Real.log r/r)^5) := by
  obtain ⟨H,hH,coarse⟩ := coarsen hf
  have ht := high_test hf (half_pos hd) hC
  obtain ⟨D,hD,select⟩ := dense_bins hf hd
  have htop : Tendsto (fun r : ℝ => 64*r/Real.log r) atTop atTop := by
    simp only [mul_div_assoc]
    exact rate_scale_top.const_mul_atTop (by norm_num)
  have hlim := tendsto_const_nhds (x := A/4) |>.div_atTop htop
  have hlim' := tendsto_const_nhds (x := (A/4)^6) |>.div_atTop
    ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp htop)
  filter_upwards [ht,htop.eventually_gt_atTop 0,(hlim.pow 6).eventually
    (ge_mem_nhds (show (0:ℝ)^6 < d by simpa)),hlim'.eventually
    (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),eventually_gt_atTop 1]
    with r hr hk hs' hδ' hr1
  let k := 64*r/Real.log r
  change 0 < k at hk
  let s := (A/4/k)^6
  have hs : 0 < s := by unfold s; positivity
  have he : k*s = (A/4)^6/k^5 := by unfold s; field_simp
  have hδ : k*s ≤ 1/2 := he.le.trans hδ'
  have hg : A*s^(5/6:ℝ) = 4*k*s := by
    unfold s
    rw [pow_five_six (by positivity)]
    field_simp
  have eq : (A/4)^6/64^5 * (Real.log r/r)^5 = k*s := by
    rw [he]; unfold k; ring_nf; rw [inv_inv]; ring
  rw [eq]
  let τ := min (1/4) (k*s/(H*(C+2)))
  have hτ : 0 < τ := by unfold τ; positivity
  have htau : τ*(H*(C+2)) ≤ k*s := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hz := ((hzero (k*s/4) (by positivity)).and
    (hprice s hs hs' (k*s/4) (by positivity))).mostly
    (show 0 < k*s/(10*(C+k*s)) by positivity)
  filter_upwards [hz,hr τ hτ,scale_top.eventually_gt_atTop 0,
    scale_top.eventually_ge_atTop (2*D/k),eventually_gt_atTop 0] with n h hn hm hl hn0
  obtain ⟨S,hS,hprob,hX⟩ := h
  have := sampleLaw_prob hf n
  rw [measureReal_compl hS,probReal_univ] at hprob
  refine ⟨S,hS,by linarith,?_,?_⟩
  · intro X hx B hb
    have h := (hX X hx).1 B hb
    rw [← scale_cube] at h
    apply le_of_mul_le_mul_right _ hm
    linarith
  intro B hb
  obtain ⟨Q,hQ,_,hw,hR⟩ := coarse n hn0 τ hτ (min_le_left _ _) B hb
  obtain ⟨L,hL,hfL,hcnt⟩ := select Q hQ
  let E := S ∩ {X | widthScale n^2 * lossOf f X B < C+k*s}
  have hgood : ∀ X ∈ E, widthScale n^2 * lossOf f X Q ≤ C+2*k*s := by
    intro X hx
    have hb' : widthScale n^2 * lossOf f X B < C+k*s := hx.2
    linarith only [hR X,hb',htau,mul_le_mul_of_nonneg_left
      (show widthScale n^2 * lossOf f X B ≤ C+1 by linarith) (show 0 ≤ H*τ by positivity)]
  rcases E.eq_empty_or_nonempty with hE | ⟨X,hx⟩
  · change (sampleLaw f n).real E ≤ _
    rw [hE,measureReal_empty]; positivity
  have hpp := (hX X hx.1).2 Q hQ
  rw [← scale_cube,hg] at hpp
  have hcount : k * widthScale n ≤ (L.card:ℝ) := by
    by_contra! hlt
    linarith only [hpp,show 0 ≤ D*s by positivity,mul_le_mul_of_nonneg_left hcnt hs.le,mul_lt_mul_of_pos_left hlt hs,
      mul_le_mul_of_nonneg_right (hgood X hx) hm.le,
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mp hl) hs.le]
  refine le_trans (measureReal_mono ?_) (hn Q hQ L hL (fun e he => ⟨hw e (hL he),hfL e he⟩) hcount)
  intro Y hy
  change widthScale n^2 * lossOf f Y Q ≤ C+1
  linarith [hgood Y hy]

/-- A nonconstant density has strictly positive Q, possibly infinite. -/
theorem budgetQ_ne_zero (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    budgetQ f ≠ 0 := by
  intro hz
  rw [budgetQ_eq hf,lintegral_eq_zero_iff' (qDens_ae hf)] at hz
  have hj := J_pos hf hne
  rw [intervalIntegral.integral_of_le zero_le_one] at hj
  apply hj.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [hz,ae_restrict_mem measurableSet_Ioc] with x hx h
  rcases (hf.nonneg x (Ioc_subset_Icc_self h)).eq_or_lt with h0|h0
  · simp [← h0, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  by_cases hd : deriv f x = 0
  · simp [hd, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  have hp : 0 < qDens f x := by unfold qDens; positivity
  exact False.elim ((ENNReal.ofReal_pos.mpr hp).ne' hx)

/-- An arbitrary positive part M of Q gives a universal lower bound.
The finite-sample assertion also covers randomized partitions. -/
theorem high_converse
    : ∃ c : ℝ, 0 < c ∧ ∀ f : ℝ → ℝ, H1Density f →
    (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → ∀ M : ℝ, 0 < M → ENNReal.ofReal M < budgetQ f →
    ∀ᶠ r : ℝ in atTop, c*M^6*(Real.log r/r)^5 ≤ D f r - sharpC*J f ∧
      ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, fits f n (widthScale n*r) R →
        c*M^6*(Real.log r/r)^5 ≤ R - sharpC*J f := by
  obtain ⟨a,ha,hP⟩ := priceP_order_lower
  refine ⟨(a/4)^6/64^5/4,by positivity,fun f hf hne M hM hQ => ?_⟩
  obtain ⟨d,hd,hp⟩ := superlevel_price hf ha hP hQ
  have hC : 0 ≤ sharpC * J f := mul_nonneg sharpC_nonneg (J_pos hf hne).le
  filter_upwards [logarithmic_sets hf hC hd (mul_pos ha hM) (fun _ he => zero_price hf he)
    hp,eventually_gt_atTop 1] with r h hr
  have hr0 : 0 < r := by linarith
  have hlog := Real.log_pos hr
  have hl := profile_gap hf hr0.le hC (by positivity) h
  refine ⟨by linarith only [hl],?_⟩
  filter_upwards [eventual_gap hf hr0.le hC (by positivity) h] with n hn R hR
  linarith only [hn R hR]

end OracleCount.HaarRisk
