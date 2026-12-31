module
public import PriceSides.InProb
import Mathlib.Tactic

/-! **Limits in probability on the two sides of the critical price**, for smooth positive slopes and for every
measurable choice of a near-best histogram. Below the jump the number of bins is twice the best one and the loss is three
times the best one. Above the jump both are the best ones. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real Set Filter Topology MeasureTheory Penalised Penalised.Extreme Penalised.Extreme.Fast
open ScanSampleRate ScanPooled MarkedBase LocateBudget MarkedPieces
open scoped Classical
variable {F : ℝ → ℝ} {w price : ℕ → ℝ} {l U α γ : ℝ} {D S : Bins} {E : Fit}

/-- For almost every sample the fit E is within one unit of the best score at the price and least width given. -/
structure NearBest (F : ℝ → ℝ) (α : ℝ) (w price : ℕ → ℝ) (E : Fit) : Prop where
  meas : ∀ᶠ n in atTop, EventMeas.Observable (E n) (iidLaw (densLaw F) n)
  near : ∀ᶠ n in atTop, ∀ᵐ X ∂iidLaw (densLaw F) n, NearMax (w n) 1 (criterion α (price n) X) (E n X)

theorem powerEstimator_near (hα : 0 ≤ α) (hw : Dense w) (hp : Tendsto (fun n => price n/gap w n) atTop (𝓝 1)) :
    NearBest F α w price (powerEstimator α w price) := by
  have hpos : ∀ᶠ n in atTop, 0 ≤ price n := by
    filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0),hp.eventually (lt_mem_nhds zero_lt_one)] with n h1 h2
    exact ((div_pos_iff_of_pos_right h1).mp h2).le
  have h := powerEstimator_rows (price := price) hα hw hpos
  exact ⟨h.mono fun n h => EventMeas.of_coded h.1 _,h.mono fun n h => Eventually.of_forall h.2⟩

theorem NearBest.row (h : NearBest F α w price E) (hα : 0 ≤ α) (hw : Dense w)
    (hlog : Tendsto (fun n : ℕ => n*w n/(log n)^3) atTop atTop)
    (hp : Tendsto (fun n => price n/gap w n) atTop (𝓝 1)) :
    Row id (gap w) (fun n => (countScale (gap w) n)⁻¹) w price F α E :=
  ⟨Regime.of_gap tendsto_id hw.gap_top hw.positive hlog,hα,hp,h.meas,h.near⟩

theorem target_eq (hF : H1Density F) (P : Conditions F D S l U) (hγ : 0 ≤ γ) :
    LocateLong.target F γ S = 2*fastConst F γ := by
  rw [← AttainedModel.allocation_eq hF P hγ,← allocation_slope]
  change _ = 2*(allocation (ext F) (LocateProfile.slope F) γ/2)
  ring

/-- **Below the jump**, in probability. The number of bins is divided by (n/L)^(1/3) and the loss by (L/n)^(2/3). -/
theorem below_prob (hF : ContDiff ℝ 2 F) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x) (hne : ∀ x ∈ Icc (0:ℝ) 1, deriv F x ≠ 0)
    (hmass : (∫ x in (0:ℝ)..1, F x) = 1) (hw : Dense w)
    (hlog : Tendsto (fun n : ℕ => n*w n/(log n)^3) atTop atTop)
    (hp : Tendsto (fun n => price n/gap w n) atTop (𝓝 1))
    (hx : Tendsto (fun n => price n-(gap w n+5/3*log (gap w n))) atTop atBot) (hE : NearBest F α w price E) :
    ConvergesProb (iidLaw (densLaw F)) (fun n X => ((E n X).card:ℝ)/countScale (gap w) n) (2*(2*fastConst F 0)) ∧
    ConvergesProb (iidLaw (densLaw F)) (realised γ F E w) (3*fastConst F γ) := by
  obtain ⟨l,U,hf,P⟩ := smooth_pieces hF hpos hne hmass
  have := hf.prob
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := abs_below (hE.row hα hw hlog hp) hf P (Finset.singleton_nonempty _) hγ hx
  rw [target_eq hf P le_rfl] at h1
  rw [target_eq hf P hγ,mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h3
  exact ⟨prob_of_abs h2 h1,prob_of_abs h4 h3⟩

/-- **Above the jump**, in probability. -/
theorem above_prob (hF : ContDiff ℝ 2 F) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x) (hne : ∀ x ∈ Icc (0:ℝ) 1, deriv F x ≠ 0)
    (hmass : (∫ x in (0:ℝ)..1, F x) = 1) (hw : Dense w)
    (hlog : Tendsto (fun n : ℕ => n*w n/(log n)^3) atTop atTop)
    (hp : Tendsto (fun n => price n/gap w n) atTop (𝓝 1))
    (hx : Tendsto (fun n => price n-(gap w n+5/3*log (gap w n))) atTop atTop) (hE : NearBest F α w price E) :
    ConvergesProb (iidLaw (densLaw F)) (fun n X => ((E n X).card:ℝ)/countScale (gap w) n) (2*fastConst F 0) ∧
    ConvergesProb (iidLaw (densLaw F)) (realised γ F E w) (fastConst F γ) := by
  obtain ⟨l,U,hf,P⟩ := smooth_pieces hF hpos hne hmass
  have := hf.prob
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := abs_above (hE.row hα hw hlog hp) hf P (Finset.singleton_nonempty _) hγ hx
  rw [target_eq hf P le_rfl] at h1
  rw [target_eq hf P hγ,mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h3
  exact ⟨prob_of_abs h2 h1,prob_of_abs h4 h3⟩

/-- **No hypotheses left.** Take f(x) = 1/2+x, w = n^(-1/2), least squares and the integrated squared error. The price L
gives twice as many bins as the price L + 2 log L and three times its loss, in probability. -/
theorem linear_prob :
    let F : ℝ → ℝ := fun x => 1/2+x
    let w : ℕ → ℝ := fun n => (n:ℝ)^(-(1/2:ℝ))
    let low := powerEstimator 1 w (gap w)
    let high := powerEstimator 1 w fun n => gap w n+2*log (gap w n)
    let N := fun (E : Fit) n X => ((E n X).card:ℝ)/countScale (gap w) n
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧
      ConvergesProb (iidLaw (densLaw F)) (N low) (2*T) ∧ ConvergesProb (iidLaw (densLaw F)) (N high) T ∧
      ConvergesProb (iidLaw (densLaw F)) (realised 1 F low w) (3*C) ∧
      ConvergesProb (iidLaw (densLaw F)) (realised 1 F high w) C := by
  intro F w low high N
  have hd (x : ℝ) : deriv F x = 1 := by simp [F]
  have hF : ContDiff ℝ 2 F := by fun_prop
  have hmass : (∫ x in (0:ℝ)..1, F x) = 1 := by
    rw [intervalIntegral.integral_add (by simp) (by simp)]; norm_num
  have hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x := fun x hx => by show (0:ℝ) < 1/2+x; linarith [hx.1]
  have hne : ∀ x ∈ Icc (0:ℝ) 1, deriv F x ≠ 0 := fun x _ => by rw [hd]; norm_num
  obtain ⟨l,U,hf,P⟩ := smooth_pieces hF hpos hne hmass
  have hw : Dense w := dense_half
  have hL := hw.gap_top
  have hll := tendsto_log_atTop.comp hL
  have p1 : Tendsto (fun n => gap w n/gap w n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    exact (div_self hn.ne').symm
  have p2 : Tendsto (fun n => (gap w n+2*log (gap w n))/gap w n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => log (gap w n)/gap w n) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
    have h := (h1.const_mul 2).const_add 1
    rw [mul_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
    field_simp
  have x1 : Tendsto (fun n => gap w n-(gap w n+5/3*log (gap w n))) atTop atBot :=
    (hll.const_mul_atTop_of_neg (by norm_num : (-(5/3):ℝ) < 0)).congr fun n => by simp only [Function.comp_apply]; ring
  have x2 : Tendsto (fun n => gap w n+2*log (gap w n)-(gap w n+5/3*log (gap w n))) atTop atTop :=
    (hll.const_mul_atTop (by norm_num : (0:ℝ) < 1/3)).congr fun n => by simp only [Function.comp_apply]; ring
  have a := below_prob (γ := 1) hF zero_le_one zero_le_one hpos hne hmass hw half_log p1 x1
    (powerEstimator_near zero_le_one hw p1)
  have b := above_prob (γ := 1) hF zero_le_one zero_le_one hpos hne hmass hw half_log p2 x2
    (powerEstimator_near zero_le_one hw p2)
  have h0 := LocatePrice.positive P (Finset.singleton_nonempty _) 0
  rw [target_eq hf P le_rfl] at h0
  exact ⟨2*fastConst F 0,fastConst F 1,h0,linear_jump.1,a.1,b.1,a.2,b.2⟩

end OracleCount.PriceSides
