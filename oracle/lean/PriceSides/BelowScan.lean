module
public import Penalised.FastEventSharp
import Mathlib.Tactic

/-! **Below the jump a short bin is found in every cell.** The scan level is L + (5/3) log L + x, now with x → -∞.
The disjoint compact blocks of the scan are pairwise independent and the expected number of successes tends to infinity.
So the probability of a success tends to one, also after a random offset that stays bounded. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real MeasureTheory ProbabilityTheory Set Filter Topology Penalised Penalised.Extreme Penalised.Extreme.Fast
open ScanBlocks ScanSteps ScanLocal ScanPin ScanBessel ScanRadial ScanTrim ScanCapped OracleCount.Penalised.Local

theorem indep_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s t : Set Ω} (h : IndepSet s t μ) :
    IndepFun (s.indicator fun _ => (1:ℝ)) (t.indicator fun _ => (1:ℝ)) μ := by
  have key (u : Set Ω) : MeasurableSpace.comap (u.indicator fun _ => (1:ℝ)) inferInstance ≤
      MeasurableSpace.generateFrom {u} := by
    refine Measurable.comap_le ?_
    let _ := MeasurableSpace.generateFrom {u}
    exact measurable_const.indicator (MeasurableSpace.measurableSet_generateFrom rfl)
  exact (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_left (indep_of_indep_of_le_right ((IndepSet_iff_Indep _ _ _).mp h) (key t)) (key s))

/-- Pairwise independent events with a large expected number of successes. -/
theorem miss_all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    {E : Fin K → Set Ω} {p : ℝ} (hm : ∀ i, MeasurableSet (E i))
    (hi : Pairwise fun i j => IndepSet (E i) (E j) μ) (hp : ∀ i, μ.real (E i) = p) (h0 : 0 < K*p) :
    1 - 1/(K*p) ≤ μ.real (⋃ i, E i) := by
  let X := fun i => (E i).indicator (fun _ => (1:ℝ))
  have hX (i) : MemLp (X i) 2 μ := (memLp_const 1).indicator (hm i).nullMeasurableSet
  have hint (i) : ∫ ω, X i ω ∂μ = p := by simp [X,integral_indicator_const _ (hm i),hp i]
  have hvar (i) : variance (X i) μ ≤ p := by
    rw [variance_eq_sub (hX i)]
    have : (X i)^2 = X i := by ext ω; by_cases h : ω ∈ E i <;> simp [X,h]
    rw [this,hint]
    nlinarith [sq_nonneg p]
  have hsum : variance (∑ i, X i) μ ≤ K*p := by
    rw [IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => indep_indicator (hi hij))]
    refine (Finset.sum_le_sum fun i _ => hvar i).trans_eq ?_
    simp
  have hmean : ∫ ω, (∑ i, X i) ω ∂μ = K*p := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hX i).integrable one_le_two]
    simp [hint]
  have hc := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun i _ => hX i) h0 (μ := μ)
  rw [hmean] at hc
  have hsub : (⋃ i, E i)ᶜ ⊆ {ω | K*p ≤ |(∑ i, X i) ω - K*p|} := by
    intro ω hω
    have : (∑ i, X i) ω = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hω (mem_iUnion.mpr ⟨i,h⟩)) _
    rw [mem_ofPred_eq,this,zero_sub,abs_neg,abs_of_pos h0]
  have h1 : μ.real (⋃ i, E i)ᶜ ≤ variance (∑ i, X i) μ/(K*p)^2 := by
    refine ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ((measure_mono hsub).trans hc)
  have h2 : variance (∑ i, X i) μ/(K*p)^2 ≤ 1/(K*p) := by
    rw [div_le_div_iff₀ (by positivity) h0]; nlinarith
  rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hm)] at h1
  linarith

theorem rare_top {x : ℕ → ℝ} (hx : Tendsto x atTop atBot) : Tendsto (fun n => rare (x n)) atTop atTop := by
  have := (tendsto_neg_atBot_atTop.comp hx).atTop_div_const (by norm_num : (0:ℝ) < 2)
  exact tendsto_exp_atTop.comp this

variable {L x : ℕ → ℝ}

/-- A short bin with a bounded offset is found in a window of macroscopic length J/L. -/
theorem scan_sure (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atBot)
    (hs : Tendsto (fun n => x n/L n) atTop (𝓝 0)) {z : ℕ → ℝ} (hz : ∀ᶠ n in atTop, 0 ≤ z n) {J : ℝ} (hj : 0 < J) (y : ℝ) :
    Tendsto (fun n => wiener.real (exceed (L n) (x n) (z n) J (fun _ => y))) atTop (𝓝 1) := by
  let v := fun n => ScanBlocks.threshold (L n) (x n) y
  let K := fun n => ⌊J/((2:ℝ)^2+2)/(L n*width (L n))⌋₊
  let p := fun n => wiener.real (tile (hit (√(v n))) 2 0)
  have hv : Tendsto v atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hL.atTop_div_const (by norm_num : (0:ℝ)<2))
    filter_upwards [hL.eventually (eventually_gt_atTop 0),
      (threshold_ratio hL hs y).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn ht
    linarith [(lt_div_iff₀ hn).mp ht]
  have hcomp := ScanCompact.compact_scan (M := 2) (by norm_num) hv
  have hcount := count_limit hL hj.le (P := 2^2) (M := 2) (by norm_num)
  have hrate : Tendsto (fun n => (K n*p n)/rare (x n)) atTop
      (𝓝 (J/(2^2+2)*(cStar*(1-1/2)*2^2)*rare y)) := by
    refine ((hcount.mul hcomp).mul (kernel_limit hL hs y)).congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop 0),hv.eventually (eventually_gt_atTop 0)] with n hn hvn
    have hk : 0 < kernel (v n) := by unfold kernel; positivity
    have hw : 0 < width (L n) := exp_pos _
    have hr : 0 < rare (x n) := exp_pos _
    change (K n:ℝ)*(L n*width (L n))*(p n/kernel (v n))*(kernel (v n)/(L n*width (L n)*rare (x n))) = _
    field_simp
  have hpos : 0 < J/(2^2+2)*(cStar*(1-1/2)*2^2)*rare y := by unfold cStar rare; positivity
  have htop : Tendsto (fun n => K n*p n) atTop atTop := by
    refine (hrate.pos_mul_atTop hpos (rare_top hx)).congr fun n => ?_
    exact div_mul_cancel₀ _ (exp_pos _).ne'
  have hlow : Tendsto (fun n => 1-1/(K n*p n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop htop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => measureReal_le_one)
  filter_upwards [htop.eventually (eventually_gt_atTop 0),hz,hL.eventually (eventually_gt_atTop 0),
    (cap_top hL).eventually (eventually_ge_atTop 2),hv.eventually (eventually_ge_atTop 0)] with n h0 hz hn hcap hvn
  have hm := miss_all (μ := wiener) (E := tiles (hit (√(v n))) 2 (K n)) (p := p n)
    (fun i => tile_meas ..) (tiles_indep (by norm_num) fun a b ha hab => tile_indep ha hab (by norm_num))
    (fun i => tile_stationary (by positivity)) h0
  rw [ScanLocal.rescale hn hz]
  refine hm.trans (measureReal_mono ?_)
  intro W hW
  obtain ⟨i,s,d,h1,h2,h3,h4,h5⟩ := mem_iUnion.mp hW
  have hlw : 0 < L n*width (L n) := mul_pos hn (exp_pos _)
  have hK : (K n:ℝ)*(2^2+2) ≤ J/(L n*width (L n)) := by
    rw [← le_div_iff₀ (by norm_num),div_right_comm]
    exact Nat.floor_le (by positivity)
  have hi : (i.val:ℝ)+1 ≤ K n := by exact_mod_cast i.isLt
  have hs0 : 0 ≤ s := le_trans (by positivity) h1
  have hsJ : s*(L n*width (L n)) ≤ J := by
    rw [← le_div_iff₀ hlw]
    refine le_trans ?_ hK
    linarith [mul_le_mul_of_nonneg_right hi (show (0:ℝ) ≤ 2^2+2 by norm_num)]
  refine ⟨s*(L n*width (L n)),⟨by positivity,hsJ⟩,d,h3,h4.trans hcap,?_⟩
  rw [horizon,mul_div_cancel_right₀ _ hlw.ne',zero_add]
  exact (hit_iff W s hvn h3).mp h5

/-- The same with the pinned radial offsets of a cell. -/
theorem bridge_sure {z C S T : ℕ → ℝ} {v : ℕ → Ends} {H c : ℝ}
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atBot)
    (hs : Tendsto (fun n => x n/L n) atTop (𝓝 0)) (hz : ∀ᶠ n in atTop, 0 ≤ z n) (hH : 0 < H)
    (hC : Tendsto C atTop (𝓝 c)) (hS : Tendsto S atTop atTop) (hT : Tendsto T atTop atTop)
    (hl : Tendsto (fun n => (S n)⁻¹ • (v n).1) atTop (𝓝 0))
    (hr : Tendsto (fun n => (T n)⁻¹ • (v n).2) atTop (𝓝 0)) :
    Tendsto (fun n => probability (L n) (x n) (z n) H (C n) (S n) (T n) (v n)) atTop (𝓝 1) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms,hms,hms'⟩ := (slopes_limit (v := v ∘ ns) (hS.comp hns) (hT.comp hns)
    (hl.comp hns) (hr.comp hns)).exists_seq_tendsto_ae
  let k := ns ∘ ms
  have hk : Tendsto k atTop atTop := hns.comp hms.tendsto_atTop
  refine ⟨ms,?_⟩
  let G := fun n => bridges H (C (k n)) (S (k n)) (T (k n)) (v (k n))
  have hm (n) : Measurable (G n) := ScanPin.meas ..
  have key : Tendsto (fun n => ∫ X, wiener.real (exceed (L (k n)) (x (k n)) (z (k n)) (2*H) (G n X)) ∂pairLaw)
      atTop (𝓝 (∫ _, (1:ℝ) ∂pairLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
      (fun n => Eventually.of_forall fun X => ?_) ?_
    · exact (measurable_measure_prodMk_left (ν := wiener)
        (joint_meas (L (k n)) (x (k n)) (z (k n)) (2*H) (hm n))).ennreal_toReal.aestronglyMeasurable
    · rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    filter_upwards [hms'] with X hX
    have hu := uniform_limit (H := H) X (hC.comp hk) hX
    obtain ⟨m,hm⟩ := (isCompact_Icc (a := 0) (b := 2*H)).image_of_continuousOn
      (joined H c X).continuous.continuousOn |>.bddAbove
    have hsure := scan_sure (hL.comp hk) (hx.comp hk) (hs.comp hk) (hk.eventually hz) (by positivity : 0 < 2*H) (m+1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsure tendsto_const_nhds ?_
      (Eventually.of_forall fun n => measureReal_le_one)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos] with n hn
    refine measureReal_mono ?_
    rintro W ⟨t,ht,d,hd,he⟩
    refine ⟨t,ht,d,hd,lt_of_le_of_lt ?_ he⟩
    have h1 := hn t ht
    rw [Real.dist_eq] at h1
    have h2 := hm (mem_image_of_mem _ ht)
    have h3 := (abs_lt.mp h1).1
    have h4 : G n X t ≤ m+1 := by
      change -1 < joined H c X t - G n X t at h3
      have h5 : joined H c X t ≤ m := h2
      linarith
    exact add_le_add_right h4 _
  simp only [integral_const,probReal_univ,one_smul] at key
  refine key.congr fun n => ?_
  exact (average _ _ _ _ (hm n)).symm

end OracleCount.PriceSides
