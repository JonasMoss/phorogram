import BiasShare.Compare
import SharpRisk.LowerBound
import Mathlib.Tactic

/-! # The limit of the weighted block risks, from below

By Fatou's lemma, first for the limit law of the counts and then over the blocks, the mean of the
least weighted losses is at least C (q t²)^{2/3} ∫ (f |f'|)^{2/3} in the limit. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.BiasShare
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {q t x : ℝ} {n T k : ℕ} {X : Fin n → ℝ}

theorem cell_nonneg {l r : ℝ} (h : l ≤ r) : 0 ≤ cell q t f X l r := by
  have : 0 ≤ bias f l r := intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _
  have : 0 ≤ r - l := sub_nonneg.2 h
  unfold cell; positivity

theorem optW_nonneg (N m J : ℕ) : 0 ≤ optW q t f X N m J :=
  opt_nonneg (fun _ _ h => cell_nonneg (node_mono N m J h.le)) m

theorem measurable_optW (n N m J : ℕ) :
    Measurable fun X : Fin n → ℝ => optW q t f X N m J :=
  opt_measurable (fun _ _ => ((((measurable_massErr_left f n _ _).pow_const 2).div_const
    _).const_mul _).const_add _) m

theorem optW_le (hf : Continuous f) (q0 : 0 ≤ q) (q1 : q ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {N m J : ℕ} (hN : 0 < N) (hm : 0 < m) : n * optW q t f X N m J ≤ blockOpt f X N m J := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [optW, ← opt_smul _ hn]
  refine opt_mono fun i j hij _ => ?_
  have h := node_strict hN hm J hij
  rw [blockCost, binLossOf_bias hf X h, cell]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hn
  · exact mul_le_of_le_one_left (intervalIntegral.integral_nonneg_of_forall h.le
      fun _ => sq_nonneg _) (pow_le_one₀ q0 q1)
  · exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (sub_pos.2 h).le) (pow_le_one₀ t0 t1)

/-- The weighted cost in terms of the normalized counts. -/
theorem cellW_eq (hn : 0 < n) {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (J : ℕ) (a δ : ℝ) {i j : ℕ} (h : i < j) (hj : j ≤ m) :
    n * cell q t f X (node N m J i) (node N m J j) -
        vecCost (q*a) δ (t • cellVec f N m J X) i j =
      q^2 * (n * bias f (node N m J i) (node N m J j) - a^2 * (((j:ℝ) - i) * δ)^3 / 12) := by
  have e : ∑ l ∈ Finset.Ico i j, vecExt (t • cellVec f N m J X) l =
      t * ∑ l ∈ Finset.Ico i j, vecExt (cellVec f N m J X) l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have : l < m := (Finset.mem_Ico.mp hl).2.trans_le hj
    simp [vecExt, this]
  rw [cell, vecCost, e, mul_pow t, mul_div_assoc (t^2), cellVec_sq f X hn hN hm J h hj]
  ring

/-- At a point of differentiability. -/
theorem blockW_liminf (hD : Dens f g) (q1 : q^2 ≤ 1) (hT : 0 < T) (hk : 0 < k)
    (hx : x ∈ Ico (0:ℝ) 1) {a : ℝ} (hd : HasDerivAt f a x) :
    ENNReal.ofReal (modelRisk (q*|a|) (t^2 * f x) (1/k) (T*k)) ≤
      liminf (fun n : ℕ => ∫⁻ X, ENNReal.ofReal (n * optW q t f X (blocks T n) (T*k)
        ⌊(blocks T n:ℝ) * x⌋₊) ∂iidLaw (densLaw f) n) atTop := by
  have := hD.prob
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hb : 0 ≤ t^2 * f x := mul_nonneg (sq_nonneg t) (hD.nonneg x)
  let J (n : ℕ) : ℕ := ⌊(blocks T n:ℝ) * x⌋₊
  let ξ (n : ℕ) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (T*k)) := cellVec f (blocks T n) (T*k) (J n)
  have hξ (n : ℕ) : Measurable (ξ n) := cellVec_measurable f n _ _ _
  have hL := limitVec_measurable (f x) (T*k)
  let μ (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin (T*k))) :=
    ⟨(iidLaw (densLaw f) n).map (ξ n), inferInstance⟩
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin (T*k))) :=
    ⟨gaussLaw.map (limitVec (f x) (T*k)), inferInstance⟩
  have hμν : Tendsto μ atTop (𝓝 ν) := cellVec_tendsto hD hT hk hx (fun _ => rfl) rfl
  let Ψ (v : EuclideanSpace ℝ (Fin (T*k))) : ℝ := opt (vecCost (q*|a|) (1/k) (t • v)) (T*k)
  have hΨ : Continuous Ψ := opt_continuous
    (fun i j => (vecCost_continuous _ _ i j).comp (continuous_const_smul t)) _
  have hΨ0 (v) : 0 ≤ Ψ v := opt_nonneg (fun i j h => vecCost_nonneg _ (by positivity) _ h) _
  have h1 := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (ν : Measure _)) (μs := fun n => (μ n : Measure _)) hΨ hΨ0
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμν hG
  have h2 : ∫⁻ v, ENNReal.ofReal (Ψ v) ∂(ν : Measure _) =
      ENNReal.ofReal (modelRisk (q*|a|) (t^2 * f x) (1/k) (T*k)) := by
    change ∫⁻ v, _ ∂(gaussLaw.map _) = _
    rw [lintegral_map hΨ.measurable.ennreal_ofReal hL, modelRisk,
      ofReal_integral_eq_lintegral_ofReal (modelOpt_integrable _ _ _ _)
        (ae_of_all _ fun γ => modelOpt_nonneg hb (by positivity) γ _)]
    refine lintegral_congr fun γ => congrArg _ (opt_congr fun i j _ hj => ?_)
    have e : t • limitVec (f x) (T*k) γ = limitVec (f x) (T*k) fun l => t * γ l := by
      ext l; simp only [limitVec, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e, vecCost_limit _ _ (hD.nonneg x) _ hj, modelCost, modelCost, ← Finset.mul_sum]
    ring
  rw [h2] at h1
  refine h1.trans ?_
  let S := (Finset.range (T*k+1) ×ˢ Finset.range (T*k+1)).filter fun p => p.1 < p.2
  let d (n : ℕ) : ℝ := ∑ p ∈ S, |(n:ℝ) * bias f (node (blocks T n) (T*k) (J n) p.1)
    (node (blocks T n) (T*k) (J n) p.2) - |a|^2 * (((p.2:ℝ) - p.1) * (1/k))^3 / 12|
  have hd0 : Tendsto d atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := S)]
    refine tendsto_finsetSum _ fun p hp => ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have h1 := bias_limit hD.cont hT hk hx.1 hd hp.2 (Nat.lt_succ_iff.mp hp.1.2)
    rw [← sq_abs a] at h1
    have h2 := (h1.sub_const (|a|^2 * (((p.2:ℝ) - p.1) * (1/k))^3 / 12)).abs
    rwa [sub_self, abs_zero] at h2
  have hd1 : Tendsto (fun n => ENNReal.ofReal (d n)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hd0
    rw [ENNReal.ofReal_zero] at h; exact h
  rw [← ENNReal.liminf_add_of_right_tendsto_zero hd1 (fun n : ℕ => ∫⁻ X, ENNReal.ofReal
    (n * optW q t f X (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊) ∂iidLaw (densLaw f) n)]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN := blocks_pos hT hn
  change ∫⁻ v, _ ∂(iidLaw (densLaw f) n).map (ξ n) ≤ _
  rw [lintegral_map hΨ.measurable.ennreal_ofReal (hξ n), Pi.add_apply]
  calc _ ≤ ∫⁻ X, (ENNReal.ofReal (n * optW q t f X (blocks T n) (T*k) (J n)) +
        ENNReal.ofReal (d n)) ∂iidLaw (densLaw f) n := by
        refine lintegral_mono fun X => ?_
        rw [← ENNReal.ofReal_add (mul_nonneg n.cast_nonneg (optW_nonneg _ _ _))
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [optW, ← opt_smul _ n.cast_nonneg]
        have h3 := opt_lip_lt (vecCost (q*|a|) (1/k) (t • ξ n X)) (fun i j => (n:ℝ) *
          cell q t f X (node (blocks T n) (T*k) (J n) i) (node (blocks T n) (T*k) (J n) j)) (T*k)
        have h4 := (le_abs_self _).trans h3
        have h5 : ∑ p ∈ S, |vecCost (q*|a|) (1/k) (t • ξ n X) p.1 p.2 - (n:ℝ) *
            cell q t f X (node (blocks T n) (T*k) (J n) p.1)
              (node (blocks T n) (T*k) (J n) p.2)| ≤ d n := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp := Finset.mem_filter.mp hp
          simp only [Finset.mem_product, Finset.mem_range] at hp
          rw [abs_sub_comm, cellW_eq hn hN hm (J n) |a| (1/k) hp.2 (Nat.lt_succ_iff.mp hp.1.2),
            abs_mul, abs_of_nonneg (sq_nonneg q)]
          exact mul_le_of_le_one_left (abs_nonneg _) q1
        change Ψ (ξ n X) ≤ _
        simp only [Ψ]
        linarith
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

theorem target_int (hD : Dens f g) :
    IntervalIntegrable (fun x => (f x * |g x|)^(2/3:ℝ)) volume 0 1 := by
  have hg : AEMeasurable g (volume.restrict (uIoc (0:ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]; exact (hD.int 0 1).1.aestronglyMeasurable.aemeasurable
  have hsq : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    (hD.cont.pow 2).intervalIntegrable _ _
  refine ((intervalIntegrable_const (c := (1:ℝ))).add (hsq.add (hD.sq 0 1))).mono_fun
    ((hD.cont.measurable.aemeasurable.mul (continuous_abs.measurable.comp_aemeasurable
      hg)).pow_const _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ f x * |g x| := mul_nonneg (hD.nonneg x) (abs_nonneg _)
  have h2 : (f x * |g x|)^(2/3:ℝ) ≤ 1 + f x * |g x| := by
    rcases le_total (f x * |g x|) 1 with h | h
    · linarith [Real.rpow_le_one h0 h (by norm_num : (0:ℝ) ≤ 2/3)]
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ 1)
      rw [Real.rpow_one] at this; linarith
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (f x - |g x|), sq_abs (g x), sq_nonneg (f x), sq_nonneg (g x)]

/-- **The blocks from below.** The average over the blocks. -/
theorem averageW (hD : Dens f g) (q0 : 0 ≤ q) (q1 : q ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) (hT : 0 < T)
    (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      T * ((q*t^2)^(2/3:ℝ) * (sharpC * ∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ))) - ε ≤
      (∑ J ∈ Finset.range (blocks T n), ∫ X, n * optW q t f X (blocks T n) (T*k) J
        ∂iidLaw (densLaw f) n) / blocks T n := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have := hD.prob
  set Λ := T * ((q*t^2)^(2/3:ℝ) * (sharpC * ∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ)))
  let V (n J : ℕ) : ℝ := ∫ X, n * optW q t f X (blocks T n) (T*k) J ∂iidLaw (densLaw f) n
  have hV0 (n J) : 0 ≤ V n J := integral_nonneg fun X =>
    mul_nonneg n.cast_nonneg (optW_nonneg _ _ _)
  have hVi (n : ℕ) (hn : 0 < n) (J : ℕ) (hJ : J < blocks T n) :
      Integrable (fun X => n * optW q t f X (blocks T n) (T*k) J) (iidLaw (densLaw f) n) :=
    (integrable_blockOpt hD hn hm hJ).mono'
      ((measurable_optW n _ _ _).const_mul _).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (optW_nonneg _ _ _))]
        exact optW_le hD.cont q0 q1 t0 t1 (blocks_pos hT hn) hm)
  let u (n : ℕ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (V n ⌊(blocks T n:ℝ) * x⌋₊)
  have hu (n) : Measurable (u n) := (step_measurable (V n) _).ennreal_ofReal
  have h1 : ENNReal.ofReal Λ ≤ ∫⁻ x, liminf (fun n => u n x) atTop ∂unitVol := by
    have e : ENNReal.ofReal Λ = ∫⁻ x, ENNReal.ofReal (T * ((q*t^2)^(2/3:ℝ) * (sharpC *
        (f x * |g x|)^(2/3:ℝ)))) ∂unitVol := by
      have hi : Integrable (fun x => T * ((q*t^2)^(2/3:ℝ) * (sharpC *
          (f x * |g x|)^(2/3:ℝ)))) unitVol :=
        (((target_int hD).1.const_mul sharpC).const_mul _).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by
        have := sharpC_nonneg
        have := hD.nonneg x
        positivity), integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [Λ]
      rw [intervalIntegral.integral_of_le zero_le_one, unitVol]
    rw [e]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_hasDeriv hD] with x hx
    have hqa : 0 ≤ q*|g x| := mul_nonneg q0 (abs_nonneg _)
    have hb : 0 ≤ t^2*f x := mul_nonneg (sq_nonneg t) (hD.nonneg x)
    have h2 := modelRisk_ge hqa hb (one_div_pos.mpr hk') hm
    have h3 : T * ((q*t^2)^(2/3:ℝ) * (sharpC * (f x * |g x|)^(2/3:ℝ))) =
        sharpC * ((q*|g x|) * (t^2*f x))^(2/3:ℝ) * ((T*k:ℕ) * (1/k)) := by
      rw [show (q*|g x|) * (t^2*f x) = (q*t^2) * (f x * |g x|) by ring,
        Real.mul_rpow (by positivity) (mul_nonneg (hD.nonneg x) (abs_nonneg _))]
      push_cast; field_simp
    rw [h3]
    refine (ENNReal.ofReal_le_ofReal h2).trans
      ((blockW_liminf hD (pow_le_one₀ q0 q1) hT hk hx.1 hx.2.1).trans_eq ?_)
    refine liminf_congr ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (ofReal_integral_eq_lintegral_ofReal
      (hVi n hn _ (floor_lt hx.1 (blocks_pos hT hn))) (ae_of_all _ fun X =>
        mul_nonneg n.cast_nonneg (optW_nonneg _ _ _))).symm
  have h2 := h1.trans (lintegral_liminf_le hu)
  have h3 (n : ℕ) (hn : 0 < n) : ∫⁻ x, u n x ∂unitVol =
      ENNReal.ofReal ((∑ J ∈ Finset.range (blocks T n), V n J) / blocks T n) := by
    rw [← step_integral _ (blocks_pos hT hn),
      ofReal_integral_eq_lintegral_ofReal (step_integrable _ _) (ae_of_all _ fun x => hV0 _ _)]
  rcases le_or_gt Λ ε with h | h
  · refine Eventually.of_forall fun n => (sub_nonpos.2 h).trans ?_
    exact div_nonneg (Finset.sum_nonneg fun J _ => hV0 n J) (Nat.cast_nonneg _)
  · have h4 : ENNReal.ofReal (Λ - ε) < ENNReal.ofReal Λ :=
      (ENNReal.ofReal_lt_ofReal_iff (hε.trans h)).2 (by linarith)
    filter_upwards [eventually_lt_of_lt_liminf (h4.trans_le h2), eventually_gt_atTop 0] with n h5 hn
    rw [h3 n hn] at h5
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 h5).le

end OracleCount.BiasShare
