module

public import Information.Rate
public import Budget.OrderPlace
public import Budget.SmallLower
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic

/-! # A positive local price gain for every nonconstant H¹ density

Localize the positive part of the risk density to a compact interior interval.
On that interval the density is bounded above and bounded away from zero.
The uniform upper bound M lets us use the single price s/M in the small-price
lower bound and avoids any integrability assumptions on negative powers of f. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.HaarRisk
open Information SharpRisk GeneralPilot

variable {f : ℝ → ℝ}

private def weight (f : ℝ → ℝ) (x : ℝ) := (f x * |deriv f x|)^(2/3:ℝ)

private theorem local_weight (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ u v d M : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧ 0 < d ∧ 0 < M ∧
      (∀ x ∈ Icc u v, d ≤ f x ∧ f x ≤ M) ∧
      0 < ∫ x in Ico u v, weight f x ∂unitVol := by
  have hj := J_pos hf hne
  rw [intervalIntegral.integral_of_le zero_le_one] at hj
  have hi : Integrable (weight f) unitVol := (riskDensity_integrable hf).1
  have hn : 0 ≤ᵐ[unitVol] weight f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
      Real.rpow_nonneg (mul_nonneg (hf.nonneg x (Ioc_subset_Icc_self hx)) (abs_nonneg _)) _
  let S := Function.support (weight f) ∩ Ioo 0 1
  have hS : 0 < volume S := by
    have h : 0 < unitVol (Function.support (weight f)) :=
      (integral_pos_iff_support_of_nonneg_ae hn hi).mp hj
    rw [unitVol,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,Measure.restrict_apply' measurableSet_Ioo] at h
    exact h
  have hS' : 0 < (volume.restrict S) S := by rw [Measure.restrict_apply_self]; exact hS
  obtain ⟨x,⟨hw,hx⟩,hs⟩ := Measure.nonempty_inter_support_of_pos hS'
  have hp : 0 < f x := by
    refine (hf.nonneg x (Ioo_subset_Icc_self hx)).lt_of_ne fun h => hw ?_
    rw [weight,← h,zero_mul,Real.zero_rpow (by norm_num)]
  have he : OracleCount.ext f x = f x := ext_eq (Ioo_subset_Icc_self hx)
  have hc : {y | OracleCount.ext f y ∈ Ioo (f x/2) (f x+1)} ∈ 𝓝 x :=
    hf.dens.cont.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (Ioo_mem_nhds hx.1 hx.2) hc)
  rw [Real.closedBall_eq_Icc] at hr'
  have huv : x-r < x+r := by linarith
  refine ⟨x-r,x+r,f x/2,f x+1,(hr' (left_mem_Icc.mpr huv.le)).1.1,huv,
    (hr' (right_mem_Icc.mpr huv.le)).1.2,by positivity,by positivity,?_,?_⟩
  · intro y hy
    obtain ⟨hy',hy₁,hy₂⟩ := hr' hy
    rw [← ext_eq (f:=f) (Ioo_subset_Icc_self hy')]
    exact ⟨hy₁.le,hy₂.le⟩
  · apply (integral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hn) hi.restrict).mpr
    have h := (Measure.mem_support_iff_forall x).mp hs (Ico (x-r) (x+r))
      (Ico_mem_nhds (by linarith) (by linarith))
    rw [Measure.restrict_apply measurableSet_Ico] at h
    rw [unitVol,Measure.restrict_restrict measurableSet_Ico,
      Measure.restrict_apply' (measurableSet_Ico.inter measurableSet_Ioc)]
    exact lt_of_lt_of_le h (measure_mono fun y hy => ⟨hy.2.1,hy.1,hy.2.2.1,hy.2.2.2.le⟩)

private theorem hist_eq {n : ℕ} (hf : H1Density f) {B : Bins} (hb : FreePartition B)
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

private theorem local_gain (hf : H1Density f) {u v d M s c : ℝ}
    (hM : 0 < M) (hbound : ∀ x ∈ Icc u v, d ≤ f x ∧ f x ≤ M)
    (hs : 0 < s) (hsd : s ≤ d) (hc : 0 < c)
    (P : ℝ → ℝ) (hP : ∀ t, 0 < t → t ≤ 1 → c*t^(5/6:ℝ) ≤ P t - P 0)
    (F : ℝ → ℝ → ℝ) (hF : ∀ t, 0 ≤ t → Integrable (F t) unitVol)
    (he : ∀ t x, x ∈ Ioc (0:ℝ) 1 → F t x = weight f x * P (t / f x)) :
    ((∫ x in Ico u v, weight f x ∂unitVol) * (c / M^(5/6:ℝ))) * s^(5/6:ℝ) ≤
      (∫ x in Ico u v, F s x ∂unitVol) - ∫ x in Ico u v, F 0 x ∂unitVol := by
  have hi : Integrable (weight f) unitVol := (riskDensity_integrable hf).1
  rw [mul_assoc,← integral_mul_const,← integral_sub (hF _ hs.le).restrict (hF _ le_rfl).restrict]
  apply integral_mono_ae (hi.restrict.mul_const _) ((hF _ hs.le).restrict.sub (hF _ le_rfl).restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ico,
    ae_restrict_of_ae (show ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc)]
    with x hx hx'
  rw [Pi.sub_apply,he _ x hx',he _ x hx',zero_div,← mul_sub]
  obtain ⟨hx₁,hx₂⟩ := hbound x (Ico_subset_Icc_self hx)
  have hp := hs.trans_le (hsd.trans hx₁)
  have hw : 0 ≤ weight f x := Real.rpow_nonneg (mul_nonneg hp.le (abs_nonneg _)) _
  apply mul_le_mul_of_nonneg_left _ hw
  refine le_trans ?_ (hP _ (div_pos hs hp) ((div_le_one hp).mpr (hsd.trans hx₁)))
  rw [show c / M^(5/6:ℝ) * s^(5/6:ℝ) = c * (s/M)^(5/6:ℝ) by
    rw [Real.div_rpow hs.le hM.le]; ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left hs.le hp hx₂) (by norm_num)) hc.le

open Budget AlmostSure

private theorem base_price (f : ℝ → ℝ) : priceG f 0 = sharpC * J f := by
  simp only [priceG,J,zero_div,priceP_zero]
  rw [intervalIntegral.integral_mul_const,mul_comm]

public theorem zero_price (hf : H1Density f) {ξ : ℝ} (hξ : 0 < ξ) :
    Sure f fun n X => ∀ B, FreePartition B →
      (sharpC*J f-ξ)*widthScale n ≤ n*lossOf f X B := by
  refine (place_sure (placePrice_fn (le_refl 0) (le_refl 0) 0 1) hf hξ).mono ?_
  filter_upwards with n X h B hB
  specialize h B hB
  rw [place_integral hf le_rfl le_rfl,base_price,place_total,hist_eq hf hB X] at h
  simpa only [sub_self,zero_mul,add_zero,widthScale] using h

public theorem localized_price (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ u v d A : ℝ, 0 < u ∧ u < v ∧ v < 1 ∧ 0 < d ∧ 0 < A ∧
      (∀ x ∈ Icc u v, d ≤ f x) ∧ ∀ s : ℝ, 0 < s → s ≤ d → ∀ ξ : ℝ, 0 < ξ →
      Sure f fun n X => ∀ B, FreePartition B →
        (sharpC*J f + A*s^(5/6:ℝ) - ξ)*widthScale n ≤ n*lossOf f X B +
          s*(B.filter fun e => u ≤ e.1 ∧ e.1 < v).card := by
  obtain ⟨u,v,d,M,hu,huv,hv,hd,hM,hbound,hpos⟩ := local_weight hf hne
  obtain ⟨c,hc,hP⟩ := priceP_order_lower
  refine ⟨u,v,d,(∫ x in Ico u v, weight f x ∂unitVol)*(c/M^(5/6:ℝ)),
    hu,huv,hv,hd,mul_pos hpos (by positivity),fun x hx => (hbound x hx).1,?_⟩
  intro s hs hsd ξ hξ
  have hg := local_gain hf hM hbound hs hsd hc priceP
    (by rw [priceP_zero]; exact hP) (priceD (ext f) (slopeOf f))
    (fun _ ht => priceD_integrable hf.dens ht) (by
      intro t x hx
      simp only [priceD,weight,slopeOf,ext_eq (Ioc_subset_Icc_self hx),indicator_of_mem hx])
  refine (place_sure (placePrice_fn hs.le (le_refl 0) u v) hf hξ).mono ?_
  filter_upwards with n X h B hB
  specialize h B hB
  rw [place_integral hf hs.le le_rfl,base_price,place_total,hist_eq hf hB X,
    sub_zero,zero_mul,add_zero] at h
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (add_le_add (le_refl (sharpC*J f)) hg) ξ) (by unfold widthScale; positivity)) h

end OracleCount.HaarRisk
