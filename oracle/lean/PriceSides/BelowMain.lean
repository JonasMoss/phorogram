module
public import PriceSides.BelowMass
public import Penalised.FastExample
import Mathlib.Tactic

/-! **The loss below the jump.** With L = 2 log(n^{-1/3}/w), let the price λ satisfy λ/L → 1 and
λ - L - (5/3) log L → -∞. Then the scaled mean loss tends to three times its limit above the jump.
This covers the whole window below the jump and the RMG price 2 log(h/w) + 2. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real Set Filter Topology MeasureTheory Penalised Penalised.Extreme Penalised.Extreme.Fast
open ScanSampleRate ScanPooled MarkedBase LocateBudget MarkedPieces
open scoped Classical
variable {F : ℝ → ℝ} {w price : ℕ → ℝ} {l U α γ : ℝ} {D S : Bins}

/-- Mixing the heights with uniform mass 1/n does not change the limit. -/
theorem mix_free (hF : H1Density F) (P : Conditions F D S l U) (hα : 0 ≤ α) (hγ : 0 < γ) (hw : Dense w)
    (hpos : ∀ᶠ n in atTop, 0 ≤ price n) :
    Tendsto (fun n => scaledRisk F α γ w price n - (countScale (gap w) n)^2 *
      ∫ X, powerLoss γ 0 (ext F) X (powerEstimator α w price n X) ∂iidLaw (densLaw (ext F)) n) atTop (𝓝 0) := by
  obtain ⟨T,h⟩ := model hF P
  have hl := h.pos
  have hU := hl.trans_le h.ordered
  have := h.dens.prob
  obtain ⟨k,hk'⟩ := exists_nat_gt γ
  obtain ⟨c,B,_,hB,hrel⟩ := hw.relative_poly k h.dens h.slopes hl hU
  obtain ⟨m,A,hm,h1,hm',hu,hf⟩ := power_range h.dens.cont h.positive hl U
  obtain ⟨K,hK,hk⟩ := curvature_cap hm (h1.1.trans h1.2) γ
  let Q := 2/(γ*(1+γ))*(1+γ)
  have hQ : 0 < Q := by unfold Q; positivity
  have hA' : 0 < A := zero_lt_one.trans_le h1.2
  have hr : Tendsto (fun n => c*relativeRate w n) atTop (𝓝 0) := by simpa using hw.relative_zero.const_mul c
  have h0 := hw.uniform_mix.small.const_mul (2*K*A*A+Q*B)
  rw [mul_zero] at h0
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hrel,powerEstimator_rows (price := price) hα hw hpos,hw.uniform_mix.valid,eventually_ge_atTop 1,
    hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),hw.scales.mass_top.eventually (eventually_ge_atTop 1),
    hw.gap_top.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)] with n hbad hfit hε hn' hr' hs hl' hA
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : (0:ℝ) < n := by linarith
  have hmass := hl'.trans ((one_le_div (zero_lt_one.trans_le hl')).mp hs)
  let μ := iidLaw (densLaw (ext F)) n
  let E := toMeasurable μ {X | ¬ Relative (ext F) X (w n) (c*relativeRate w n)}
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have hp : μ.real E ≤ B/n^(k+2) := by
    have e : μ.real E = μ.real {X | ¬ Relative (ext F) X (w n) (c*relativeRate w n)} := by simp [E,Measure.real]
    rw [e]; exact hbad
  let G := fun ε X => powerLoss γ ε (ext F) X (powerEstimator α w price n X)
  have crude {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) (X) : 0 ≤ G ε X ∧ G ε X ≤ Q*(n:ℝ)^(k+1) :=
    power_loss_crude h.dens.cont hγ h.positive (fun t ht => (hf t ht).2.trans hA) hn hmass hε (hfit.2 X).valid hk'.le
  have hint {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) : Integrable (G ε) μ :=
    (integrable_const (Q*(n:ℝ)^(k+1))).mono' (coded_power_measurable hfit.1 γ ε _).aestronglyMeasurable
      (Eventually.of_forall fun X => by rw [Real.norm_eq_abs,abs_of_nonneg (crude hε X).1]; exact (crude hε X).2)
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hd (X) : |G (1/n) X-G 0 X| ≤ 2*K*A*A*(1/n)+E.indicator (fun _ => Q*(n:ℝ)^(k+1)) X := by
    by_cases hX : X ∈ E
    · rw [indicator_of_mem hX]
      have h2 := crude hε X
      have h3 := crude z X
      have : 0 ≤ 2*K*A*A*(1/(n:ℝ)) := by positivity
      rw [abs_le]
      constructor <;> linarith [h2.1,h2.2,h3.1,h3.2]
    · rw [indicator_of_notMem hX,add_zero]
      have hX' : Relative (ext F) X (w n) (c*relativeRate w n) := by
        by_contra h'
        exact hX (subset_toMeasurable μ _ h')
      have h2 := (power_loss_good h.dens.cont h.slopes hl hγ.le hm h1 hm' hu hf hK hk hr' hX' (hfit.2 X).valid hε).1
      simpa only [G,powerLoss_zero] using h2
  have hi : Integrable (E.indicator fun _ => Q*(n:ℝ)^(k+1)) μ := (integrable_const _).indicator hE
  have hb : |(∫ X, G (1/n) X ∂μ)-∫ X, G 0 X ∂μ| ≤ (2*K*A*A+Q*B)*(1/n) := by
    rw [← integral_sub (hint hε) (hint z)]
    refine abs_integral_le_integral_abs.trans ((integral_mono ((hint hε).sub (hint z)).abs
      ((integrable_const _).add hi) hd).trans ?_)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi,integral_indicator_const _ hE,integral_const,probReal_univ,one_smul,
      smul_eq_mul,add_mul]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq ?_)
    field_simp
    ring
  unfold scaledRisk
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

/-- **Three times the best loss below the jump**, for finitely many pieces, each flat or with slope bounded away
from zero. -/
theorem price_below_pieces (hF : H1Density F) (P : Conditions F D S l U) (hS : S.Nonempty)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hw : Dense w) (hlog : Tendsto (fun n : ℕ => n*w n/(log n)^3) atTop atTop)
    (hp : Tendsto (fun n => price n/gap w n) atTop (𝓝 1))
    (hx : Tendsto (fun n => price n-(gap w n+5/3*log (gap w n))) atTop atBot) :
    Tendsto (scaledRisk F α γ w price) atTop (𝓝 (3*fastConst F γ)) := by
  have hpos : ∀ᶠ n in atTop, 0 ≤ price n := by
    filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0),hp.eventually (lt_mem_nhds zero_lt_one)] with n h1 h2
    exact ((div_pos_iff_of_pos_right h1).mp h2).le
  have hrow := powerEstimator_rows (price := price) hα hw hpos
  have r : Row id (gap w) (fun n => (countScale (gap w) n)⁻¹) w price F α (powerEstimator α w price) :=
    ⟨Regime.of_gap tendsto_id hw.gap_top hw.positive hlog,hα,hp,hrow.mono fun n h => EventMeas.of_coded h.1 _,
      hrow.mono fun n h => Eventually.of_forall h.2⟩
  have h := below_full r hF P hS hγ hx
  rw [← AttainedModel.allocation_eq hF P hγ,show LocateProfile.slope F = Fast.slope F from rfl,allocation_slope] at h
  rcases hγ.eq_or_lt with rfl|hγ'
  · refine h.congr fun n => ?_
    simp only [MarkedSplit.full,MarkedBase.mix,ite_true,inv_inv,scaledRisk,data,hF.law_ext,id_eq]
  · have h2 := (mix_free hF P hα hγ' hw hpos).add h
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    simp only [MarkedSplit.full,MarkedBase.mix,hγ'.ne',ite_false,inv_inv,data,hF.law_ext,id_eq]
    ring

/-- A smooth positive slope is one piece. -/
theorem smooth_pieces (hF : ContDiff ℝ 2 F) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x)
    (hne : ∀ x ∈ Icc (0:ℝ) 1, deriv F x ≠ 0) (hmass : (∫ x in (0:ℝ)..1, F x) = 1) :
    ∃ l U : ℝ, H1Density F ∧ Conditions F {(0,1)} {(0,1)} l U := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hD : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) F by norm_num; exact hF)).2.2
  have hf : H1Density F := ⟨hF1.contDiffOn.absolutelyContinuousOnInterval,
    (hD.continuous.pow 2).intervalIntegrable _ _,fun x hx => (hpos x hx).le,hmass⟩
  have ne : (Icc (0:ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  obtain ⟨x₀,h₀,hmin⟩ := isCompact_Icc.exists_isMinOn ne hF1.continuous.continuousOn
  obtain ⟨x₁,h₁,hmax⟩ := isCompact_Icc.exists_isMaxOn ne hF1.continuous.continuousOn
  obtain ⟨x₂,h₂,hdmin⟩ := isCompact_Icc.exists_isMinOn ne hD.continuous.abs.continuousOn
  obtain ⟨x₃,_,hdmax⟩ := isCompact_Icc.exists_isMaxOn ne hD.continuous.abs.continuousOn
  obtain ⟨K₁,hK₁⟩ := hF1.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (0:ℝ) 1) isCompact_Icc
  obtain ⟨K₂,hK₂⟩ := hD.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (0:ℝ) 1) isCompact_Icc
  have hlo (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : F x₀ ≤ ext F x := by rw [ext_eq hx]; exact hmin hx
  have hhi (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ext F x ≤ F x₁ := by rw [ext_eq hx]; exact hmax hx
  let T := max (K₁:ℝ) |deriv F x₃|
  have hT : 0 ≤ T := (abs_nonneg _).trans (le_max_right _ _)
  refine ⟨F x₀,F x₁,hf,one_bin,Finset.Subset.refl _,hpos x₀ h₀,hlo,hhi,?_,fun e he h => (h he).elim⟩
  intro e he
  obtain rfl := Finset.mem_singleton.mp he
  refine ⟨deriv F,|deriv F x₂|,T,max T K₂,1,abs_pos.mpr (hne x₂ h₂),hT,hT.trans (le_max_left _ _),one_pos,
    le_rfl,le_rfl,?_,hf.dens.cont,hD.continuous.continuousOn,
    fun x _ => (hF1.differentiable one_ne_zero x).hasDerivAt,hlo,hhi,abs_nonneg _,fun x hx => hdmin hx,
    fun x hx => (hdmax hx).trans (le_max_right _ _),le_max_left _ _,?_⟩
  · intro x hx y hy
    rw [ext_eq hx,ext_eq hy]
    exact (hK₁.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · intro x hx y hy
    rw [rpow_one]
    exact (hK₂.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- **The loss below the jump, for every smooth positive slope.** -/
theorem price_below (hF : ContDiff ℝ 2 F) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x) (hne : ∀ x ∈ Icc (0:ℝ) 1, deriv F x ≠ 0)
    (hmass : (∫ x in (0:ℝ)..1, F x) = 1) (hw : Dense w)
    (hlog : Tendsto (fun n : ℕ => n*w n/(log n)^3) atTop atTop)
    (hp : Tendsto (fun n => price n/gap w n) atTop (𝓝 1))
    (hx : Tendsto (fun n => price n-(gap w n+5/3*log (gap w n))) atTop atBot) :
    Tendsto (scaledRisk F α γ w price) atTop (𝓝 (3*fastConst F γ)) := by
  obtain ⟨l,U,hf,P⟩ := smooth_pieces hF hpos hne hmass
  exact price_below_pieces hf P (Finset.singleton_nonempty _) hα hγ hw hlog hp hx

/-- The price 2 log(c h/w) + 2, where h = (L/n)^(1/3) and c h is a bin width. -/
def rmgPrice (c : ℝ) (w : ℕ → ℝ) (n : ℕ) := 2*log (c*(countScale (gap w) n)⁻¹/w n)+2

/-- It equals L + (2/3) log L + 2 log c + 2. -/
theorem rmg_eq (hw : Dense w) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, rmgPrice c w n = gap w n+2/3*log (gap w n)+(2*log c+2) := by
  filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0),hw.positive,eventually_gt_atTop 0] with n hL hw' hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : gap w n = 2*log ((n:ℝ)^(-(1/3:ℝ))/w n) := rfl
  rw [log_div (by positivity) hw'.ne',log_rpow hn'] at e
  have hs : countScale (gap w) n = ((n:ℝ)/gap w n)^(1/3:ℝ) := rfl
  have hq : 0 < (n:ℝ)/gap w n := by positivity
  rw [rmgPrice,hs,log_div (by positivity) hw'.ne',log_mul hc.ne' (by positivity),log_inv,log_rpow hq,
    log_div hn'.ne' hL.ne']
  linarith

/-- **The RMG price lies on the bad side**: it costs three times the best loss, for every constant c. -/
theorem rmg_below (hF : ContDiff ℝ 2 F) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < F x) (hne : ∀ x ∈ Icc (0:ℝ) 1, deriv F x ≠ 0)
    (hmass : (∫ x in (0:ℝ)..1, F x) = 1) (hw : Dense w)
    (hlog : Tendsto (fun n : ℕ => n*w n/(log n)^3) atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (scaledRisk F α γ w (rmgPrice c w)) atTop (𝓝 (3*fastConst F γ)) := by
  have he := rmg_eq hw hc
  have hll := tendsto_log_atTop.comp hw.gap_top
  refine price_below hF hα hγ hpos hne hmass hw hlog ?_ ?_
  · have h1 : Tendsto (fun n => log (gap w n)/gap w n) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hw.gap_top
    have h := ((h1.const_mul (2/3)).const_add 1).add ((tendsto_const_nhds (x := 2*log c+2)).div_atTop hw.gap_top)
    rw [mul_zero,add_zero,add_zero] at h
    refine h.congr' ?_
    filter_upwards [he,hw.gap_top.eventually (eventually_gt_atTop 0)] with n h1 h2
    rw [h1]
    field_simp
  · have h : Tendsto (fun n => -1*log (gap w n)+(2*log c+2)) atTop atBot :=
      (hll.const_mul_atTop_of_neg (by norm_num : (-1:ℝ) < 0)).atBot_add tendsto_const_nhds
    refine h.congr' ?_
    filter_upwards [he] with n h1
    rw [h1]
    ring

/-- The least width n^(-1/2) is wide enough. -/
theorem half_log : Tendsto (fun n : ℕ => n*(n:ℝ)^(-(1/2:ℝ))/(log n)^3) atTop atTop := by
  have hh : Tendsto (fun n : ℕ => (log (n:ℝ))^3 / (n:ℝ)^(1/2:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨hh,?_⟩)).congr' ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    simp only [mem_Ioi]
    positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Pi.inv_apply,inv_div]
  congr 1
  nth_rw 2 [← rpow_one (n:ℝ)]
  rw [← rpow_add hn']
  norm_num

/-- **No hypotheses left.** For f(x) = 1/2+x, w = n^(-1/2) and squared error, the RMG price costs three times
the least limit, which is positive. -/
theorem linear_rmg {c : ℝ} (hc : 0 < c) :
    let F : ℝ → ℝ := fun x => 1/2+x
    let w : ℕ → ℝ := fun n => (n:ℝ)^(-(1/2:ℝ))
    0 < fastConst F 1 ∧ Tendsto (scaledRisk F 1 1 w (rmgPrice c w)) atTop (𝓝 (3*fastConst F 1)) := by
  intro F w
  have hd (x : ℝ) : deriv F x = 1 := by simp [F]
  have hF : ContDiff ℝ 2 F := by fun_prop
  have hmass : (∫ x in (0:ℝ)..1, F x) = 1 := by
    rw [intervalIntegral.integral_add (by simp) (by simp)]; norm_num
  refine ⟨linear_jump.1,rmg_below hF zero_le_one zero_le_one (fun x hx => by show (0:ℝ) < 1/2+x; linarith [hx.1])
    (fun x _ => by rw [hd]; norm_num) hmass dense_half half_log hc⟩

end OracleCount.PriceSides
