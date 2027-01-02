module

public import PseudoRegular.PathSureIntegral
public import PseudoRegular.PathBestGrid
import Mathlib.Tactic

/-! # From uniform comparisons on a common curve to limits of prices -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure SharpRisk SharpCount.Mesh

variable {L s s' a ε τ : ℝ} {r r' : Bool} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

def pathPrice (r : Bool) (s : ℝ) := if r then priceU s else Budget.priceP s

@[simp] theorem pathPrice_zero (r : Bool) : pathPrice r 0 = sharpC := by
  simp [pathPrice,priceU_zero,Budget.priceP_zero]

theorem pathBest_zero_le (r : Bool) (hs : 0 ≤ s) (w : ℝ → ℝ) (hL : 0 ≤ L) :
    pathBest false 0 w L ≤ pathBest r s w L := by
  have := pathPart_nonempty hL
  refine le_ciInf fun B => (pathBest_le false le_rfl w B.2).trans ?_
  rw [pathPay_zero,pathPay_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem pathBest_choose (r : Bool) (s : ℝ) (w : ℝ → ℝ) (hL : 0 ≤ L) :
    ∃ B, PartOn 0 L B ∧ (r = false → MergeStable s w B) ∧
      pathPay r s w B ≤ pathBest r s w L + 1 := by
  cases r
  · obtain ⟨B,hb,hm,hp⟩ := mergeStable_approx s w hL one_pos
    exact ⟨B,hb,fun _ => hm,hp.le⟩
  obtain ⟨B,hb,hp⟩ := pathBest_approx true s w hL one_pos
  exact ⟨B,hb,by simp,hp.le⟩

private theorem pathCompare_fin {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 L))
    (hs : 0 ≤ s) (hs' : 0 ≤ s') (ha : 0 ≤ a) (hL : 0 < L)
    (hv : pathBest r' s' w L + 1 ≤ 4*L)
    (hq : ∀ B : Bins, PartOn 0 L B → pathPay r' s' w B ≤ 5*L →
      (r' = false → MergeStable s' w B) →
      thinCost r s (pathContact w B L) ≤ a * thinCost r' s' (pathContact w B L) + ε*L) :
    pathBest r s w L/L - pathBest false 0 w L/L -
      (1+a) * (pathBest r' s' w L/L - pathBest false 0 w L/L) ≤ ε + (1+a)/L := by
  obtain ⟨B,hb,hm,hpay⟩ := pathBest_choose r' s' w hL.le
  have hc := hq B hb (hpay.trans (hv.trans (by linarith))) hm
  obtain ⟨h1,h2⟩ := pathSandwich_pair r r' hs hs' hL.le hw hb hpay
  have h3 := mul_le_mul_of_nonneg_left h2 ha
  apply le_of_mul_le_mul_right _ hL
  simp only [sub_mul,add_mul,mul_assoc,div_mul_cancel₀ _ hL.ne']
  linarith only [h1,hc,h3]

def pathRate (W : ℝ≥0 → Ω → ℝ) (r : Bool) (s L : ℝ) (ω : Ω) :=
  pathBest r s (fun t => W t.toNNReal ω) L / L

theorem pathRate_integrable (h : IsBrownianReal W P) (r : Bool) (hs : 0 ≤ s) (L : ℝ) :
    Integrable (pathRate W r s L) P := (pathBest_integrable h r hs L).div_const L

theorem pathRate_tendsto (h : IsBrownianReal W P) (r : Bool) (hs : 0 ≤ s) :
    Tendsto (fun L : ℝ => ∫ ω, pathRate W r s L ω ∂P) atTop (𝓝 (pathPrice r s)) := by
  simp only [pathRate,integral_div]
  exact pathBest_tendsto h r hs

theorem pathRate_moment (h : IsBrownianReal W P) (r : Bool)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hL : 1 ≤ L) :
    Integrable (fun ω => pathRate W r s L ω ^ 2) P ∧
      (∫ ω, pathRate W r s L ω ^ 2 ∂P) ≤ 2 * (fourth + 3) := by
  have hp := zero_lt_one.trans_le hL
  simp only [pathRate,div_pow,integral_div]
  exact ⟨(pathBest_memLp h r hs hL).integrable_sq.div_const _,
    (div_le_iff₀ (by positivity)).mpr (pathBest_sq_moment_uniform h r hs hs1 hL)⟩

theorem pathSure_price_cost (h : IsBrownianReal W P) (r : Bool)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 < τ) :
    PathSure P fun K ω =>
      pathBest r s (fun t => W t.toNNReal ω) (K*τ) + 1 ≤ 4*(K*τ) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have ht : Tendsto (fun K : ℕ => (K:ℝ)*τ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hτ
  intro δ hδ
  refine ⟨1,one_pos,?_⟩
  filter_upwards [((pathBest_high_prob_tendsto h).comp ht).eventually_le_const hδ]
    with K hK _
  refine le_trans ?_ hK
  exact measureReal_mono fun ω hn => ⟨r,s,hs,hs1,not_le.mp hn⟩

/-- A uniform comparison over all affordable competitors implies a
comparison of limiting excess prices. A bin-priced reference competitor
may be required to satisfy the local merge condition. -/
theorem pathPrice_compare (h : IsBrownianReal W P)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hs' : 0 ≤ s') (hs1' : s' ≤ 1)
    (ha : 0 ≤ a) (hτ : 0 < τ)
    (hq : PathSure P fun K ω => ∀ B : Bins, PartOn 0 (K*τ) B →
      pathPay r' s' (fun t => W t.toNNReal ω) B ≤ 5*(K*τ) →
      (r' = false → MergeStable s' (fun t => W t.toNNReal ω) B) →
      thinCost r s (pathContact (fun t => W t.toNNReal ω) B (K*τ)) ≤
        a * thinCost r' s' (pathContact (fun t => W t.toNNReal ω) B (K*τ)) + ε*(K*τ)) :
    pathPrice r s - sharpC ≤ (1+a)*(pathPrice r' s' - sharpC) + ε := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let T := fun K : ℕ => (K:ℝ)*τ
  have ht : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hτ
  let Y := fun K ω => pathRate W r s (T K) ω - pathRate W false 0 (T K) ω -
    (1+a) * (pathRate W r' s' (T K) ω - pathRate W false 0 (T K) ω)
  let U := fun K => pathRate W r s (T K)
  let v := fun K => ε + (1+a) / T K
  have hy : PathSure P fun K ω => Y K ω ≤ v K := by
    apply (hq.and (pathSure_price_cost h r' hs' hs1' hτ)).mono
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with K hK
    filter_upwards [h.cont] with ω hw hp
    exact pathCompare_fin (hw.comp continuous_real_toNNReal).continuousOn hs hs' ha hK hp.2 hp.1
  have hi (K) : Integrable (Y K) P :=
    ((pathRate_integrable h r hs _).sub (pathRate_integrable h false le_rfl _)).sub
      (((pathRate_integrable h r' hs' _).sub (pathRate_integrable h false le_rfl _)).const_mul _)
  have hlim : Tendsto (fun K => ∫ ω, Y K ω ∂P) atTop
      (𝓝 (pathPrice r s - sharpC - (1+a) * (pathPrice r' s' - sharpC))) := by
    have hx := (pathRate_tendsto h false (s := 0) le_rfl).comp ht
    rw [pathPrice_zero] at hx
    refine (((pathRate_tendsto h r hs).comp ht |>.sub hx).sub
      ((((pathRate_tendsto h r' hs').comp ht).sub hx).const_mul (1+a))).congr ?_
    intro K
    have h0 := pathRate_integrable h false (s := 0) le_rfl (T K)
    have h1 := pathRate_integrable h r hs (T K)
    have h2 := pathRate_integrable h r' hs' (T K)
    unfold Y
    have hf : Integrable (fun ω => pathRate W r s (T K) ω - pathRate W false 0 (T K) ω) P :=
      h1.sub h0
    have hg : Integrable (fun ω => pathRate W r' s' (T K) ω - pathRate W false 0 (T K) ω) P :=
      h2.sub h0
    rw [integral_sub hf (hg.const_mul (1+a))]
    simp only [Function.comp_apply,integral_sub h1 h0,integral_const_mul,integral_sub h2 h0]
  have hw : Tendsto v atTop (𝓝 ε) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := 1+a)).div_atTop ht).const_add ε
  rw [add_comm _ ε,← sub_le_iff_le_add]
  apply hy.integral_limit_le (U := U) (M := 2*(fourth+3)) hi _ _ _ hlim hw
  · filter_upwards [ht.eventually (eventually_ge_atTop 1)] with K hK
    exact pathRate_moment h r hs hs1 hK
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with K hK
    refine Eventually.of_forall fun ω => ?_
    let w := fun t : ℝ => W t.toNNReal ω
    have h1 : 0 ≤ pathRate W false 0 (T K) ω :=
      div_nonneg (pathBest_nonneg false le_rfl w hK.le) hK.le
    have h2 : pathRate W false 0 (T K) ω ≤ pathRate W r' s' (T K) ω :=
      div_le_div_of_nonneg_right (pathBest_zero_le r' hs' w hK.le) hK.le
    exact (sub_le_self _ (mul_nonneg (by positivity : 0 ≤ 1+a)
      (sub_nonneg.mpr h2))).trans (sub_le_self _ h1)
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with K hK
  exact le_add_of_nonneg_right (div_nonneg (by positivity) hK.le)

end OracleCount.PseudoRegular
