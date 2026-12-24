module
public import HaarRisk.FiniteRate
public import Budget.Main
import Mathlib.Tactic

/-! A price only on a superlevel set. This lets the information lower
bound see arbitrarily much of Q, even when Q is infinite. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk AlmostSure Budget
variable {f : ℝ → ℝ}

private theorem cutoff_price (hf : H1Density f) {d s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ᵐ x ∂unitVol, ext f x ≠ d) :
    PriceFn (fun x => if d ≤ ext f x then s else 0) s := by
  refine ⟨fun x => by split <;> simp [hs],fun x => by split <;> simp [hs],?_,?_⟩
  · filter_upwards [hd] with x hx
    rcases hx.lt_or_gt with h | h
    · filter_upwards [hf.dens.cont.continuousAt (Iio_mem_nhds h)] with y hy
      simp [not_le.mpr h,not_le.mpr (show ext f y < d from hy)]
    · filter_upwards [hf.dens.cont.continuousAt (Ioi_mem_nhds h)] with y hy
      simp [h.le,(show d < ext f y from hy).le]
  · intro F hF
    have h := Integrable.piecewise (μ := unitVol) (measurableSet_le (measurable_const (a:=d))
      hf.dens.cont.measurable).nullMeasurableSet (hF s hs).restrict (hF 0 le_rfl).restrict
    refine h.congr (ae_of_all _ fun x => ?_)
    by_cases hx : d ≤ ext f x <;> simp [piecewise,hx]

theorem high_hist_eq {n : ℕ} (hf : H1Density f) {B : Bins} (hb : FreePartition B)
    (X : Fin n → ℝ) : histLoss f X B = lossOf f X B := by
  rw [← histLoss_ext f X B, hb.histLoss_cont X hf.dens.cont]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨hl,hlr,hr⟩ := hb.proper e he
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlr.le]
  intro x hx
  dsimp only
  rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1,hx.2.trans hr⟩)]

theorem superlevel_price (h : H1Density f) {M c : ℝ} (hc : 0 < c)
    (hP : ∀ s : ℝ, 0 < s → s ≤ 1 → c * s^(5/6:ℝ) ≤ priceP s - sharpC)
    (hMQ : ENNReal.ofReal M < budgetQ f) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, 0 < t → t ≤ d → ∀ ξ : ℝ, 0 < ξ →
      Sure f fun n X => ∀ B, FreePartition B →
        (sharpC*J f + c*M*t^(5/6:ℝ) - ξ)*widthScale n ≤ n*lossOf f X B +
          t*(B.filter fun e => d ≤ ext f e.1).card := by
  -- the part of Q where f is at least 1/(k+1)
  let q (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
    {x | 1/((k:ℝ)+1) ≤ ext f x}.indicator (fun x => ENNReal.ofReal (qDens f x)) x
  have hS (k : ℕ) : MeasurableSet {x | 1/((k:ℝ)+1) ≤ ext f x} :=
    measurableSet_le measurable_const h.dens.cont.measurable
  have hmono (x : ℝ) : Monotone fun k => q k x := by
    intro i j hij
    refine indicator_le_indicator_of_subset (fun y hy => ?_) (fun _ => bot_le) x
    have h1 : (i:ℝ) ≤ j := by exact_mod_cast hij
    have h2 : 1/((i:ℝ)+1) ≤ ext f y := hy
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans h2
  have hsup : budgetQ f = ⨆ k, ∫⁻ x in Ioc (0:ℝ) 1, q k x := by
    rw [budgetQ_eq h, ← lintegral_iSup' (fun k => (qDens_ae h).indicator (hS k))
      (ae_of_all _ hmono)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx' := Ioc_subset_Icc_self hx
    refine le_antisymm ?_ (iSup_le fun k => indicator_le_self _ _ x)
    rcases (h.nonneg x hx').eq_or_lt with h0 | h0
    · rw [qDens, ← h0, Real.zero_rpow (by norm_num), mul_zero, ENNReal.ofReal_zero]
      exact bot_le
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt h0
      have hm : x ∈ {x | 1/((k:ℝ)+1) ≤ ext f x} := by
        rw [mem_ofPred_eq, ext_eq hx']; exact hk.le
      exact le_iSup_of_le k
        (indicator_of_mem hm (fun x => ENNReal.ofReal (qDens f x))).ge
  rw [hsup] at hMQ
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hMQ
  have hcnt := Measure.countable_meas_level_set_pos (μ := unitVol) h.dens.cont.measurable
  have hpos : 0 < volume (Ioo (0:ℝ) (1/(k+1:ℝ))) := by rw [Real.volume_Ioo,sub_zero]; positivity
  obtain ⟨d,hd,hd'⟩ := Set.not_subset.mp (show ¬ Ioo (0:ℝ) (1/(k+1:ℝ)) ⊆ _ from
    fun he => hpos.ne' ((hcnt.mono he).measure_zero volume))
  have hnull : ∀ᵐ x ∂unitVol, ext f x ≠ d := by
    rw [ae_iff]
    simpa using (nonpos_iff_eq_zero.mp (not_lt.mp hd'))
  refine ⟨d,hd.1,fun t ht htd ξ hξ => ?_⟩
  let τ := fun x => if d ≤ ext f x then t else 0
  have hp : PriceFn τ t := cutoff_price h ht.le hnull
  let F := priceD (ext f) (slopeOf f)
  let g := fun x => F (τ x) x - F 0 x
  have hi := hp.int F (fun _ hs => priceD_integrable h.dens hs)
  have hj : Integrable (F 0) unitVol := priceD_integrable h.dens le_rfl
  have he (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : g x = gainD f (τ x) x := by
    simp only [g,F,priceD,slopeOf,ext_eq (Ioc_subset_Icc_self hx),indicator_of_mem hx,
      zero_div,priceP_zero,gainD,mul_sub]
  have hn : 0 ≤ᵐ[unitVol] g := (ae_restrict_mem measurableSet_Ioc).mono fun x hx => by
    change 0 ≤ g x
    rw [he x hx]
    exact gainD_nonneg (hp.nonneg x) (h.nonneg x (Ioc_subset_Icc_self hx))
  have h1 : ENNReal.ofReal (c * t^(5/6:ℝ)) * ENNReal.ofReal M ≤
      ENNReal.ofReal (∫ x, g x ∂unitVol) := by
    refine (mul_le_mul_right hk.le _).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (show Integrable g unitVol from hi.sub hj) hn,
      ← lintegral_const_mul'' _ ((qDens_ae h).indicator (hS k))]
    refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
    rw [he x hx]
    have hx' := Ioc_subset_Icc_self hx
    by_cases h0 : x ∈ {x | 1/((k:ℝ)+1) ≤ ext f x}
    · have hτ : τ x = t := by simp [τ, hd.2.le.trans (show 1/(k+1:ℝ) ≤ ext f x from h0)]
      simp only [indicator_of_mem h0,hτ]
      have htk := htd.trans hd.2.le
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ofPred_eq, ext_eq hx'] at h0
      have hf : 0 < f x := lt_of_lt_of_le (by positivity) h0
      have h2 := hP (t / f x) (div_pos ht hf) ((div_le_one hf).mpr (htk.trans h0))
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ (f x * |deriv f x|)^(2/3:ℝ)))
      rw [mul_left_comm, weight_eq (abs_nonneg _) hf ht.le, qDens]; ring
    · simp only [indicator_of_notMem h0, mul_zero, zero_le]
  rw [← ENNReal.ofReal_mul (by positivity)] at h1
  have hg := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hn)).mp h1
  have hz : (∫ x, F 0 x ∂unitVol) = sharpC * J f := by
    rw [show (∫ x, F 0 x ∂unitVol) = priceG f 0 from (priceG_unit f 0).symm]
    simp only [priceG,J,zero_div,priceP_zero]
    rw [intervalIntegral.integral_mul_const,mul_comm]
  unfold g at hg
  rw [integral_sub hi hj,hz] at hg
  refine (place_sure hp h hξ).mono ?_
  filter_upwards with n X hX B hB
  specialize hX B hB
  have hsum : ∑ e ∈ B, τ e.1 = t*(B.filter fun e => d ≤ ext f e.1).card := by
    simp [τ,← Finset.sum_filter,mul_comm]
  rw [hsum,high_hist_eq h hB X] at hX
  apply le_trans _ hX
  apply mul_le_mul_of_nonneg_right _ (by unfold widthScale; positivity)
  change _ ≤ (∫ x, F (τ x) x ∂unitVol) - ξ
  linarith
end OracleCount.HaarRisk
