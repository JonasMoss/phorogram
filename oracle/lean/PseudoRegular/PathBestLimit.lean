module

public import PseudoRegular.BinGridLimit
import Mathlib.Tactic

/-! # Expected Brownian path optima on arbitrary positive horizons -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure SharpRisk

variable {L s : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

theorem pathBest_nonpos_horizon (r : Bool) (s : ℝ) (w : ℝ → ℝ) (hL : L ≤ 0) :
    pathBest r s w L = 0 := by
  have hem (B) (hb : PartOn 0 L B) : B = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
    have := hb.proper _ he
    linarith
  have h0 : PartOn 0 L ∅ := ⟨by simp,by simp,
    fun _ h => ((h.1.trans_lt h.2).not_ge hL).elim⟩
  have : Nonempty {B : Bins // PartOn 0 L B} := ⟨_,h0⟩
  have he (B : {B : Bins // PartOn 0 L B}) : pathPay r s w B.val = 0 := by
    rw [hem _ B.2]
    cases r <;> simp [pathPay,thinCount,runs,runStarts]
  simp only [pathBest,he,ciInf_const]

theorem pathBest_integrable (h : IsBrownianReal W P) (r : Bool) (hs : 0 ≤ s) (L : ℝ) :
    Integrable (fun ω => pathBest r s (fun t => W t.toNNReal ω) L) P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  rcases le_or_gt L 0 with hL|hL
  · simp only [pathBest_nonpos_horizon r s _ hL]
    exact integrable_const _
  simp_rw [pathBest_unit r s hL]
  cases r
  · exact pathUnit_bin_integrable (gridLaw_rescale h hL) (pathRescale_continuous h L) hs hL.le
  exact pathValue_integrable (gridLaw_rescale h hL) (pathRescale_continuous h L) hs
    zero_le_one hL.le

theorem pathBest_aestronglyMeasurable (h : IsBrownianReal W P) (r : Bool) (hs : 0 ≤ s) (L : ℝ) :
    AEStronglyMeasurable (fun ω => pathBest r s (fun t => W t.toNNReal ω) L) P :=
  (pathBest_integrable h r hs L).aestronglyMeasurable

private def priceRiskMode (r : Bool) (s d : ℝ) (m : ℕ) :=
  if r then runRisk s 1 1 d m else Budget.priceRisk s 1 1 d m

private theorem pathBest_approx_tendsto (h : IsBrownianReal W P) (r : Bool) (hs : 0 ≤ s)
    (hL : 0 < L) :
    Tendsto (fun n : ℕ => priceRiskMode r s (L/(n+1).factorial) (n+1).factorial) atTop
      (𝓝 (∫ ω, pathBest r s (fun t => W t.toNNReal ω) L ∂P)) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  simp_rw [pathBest_unit r s hL]
  cases r
  · exact binRisk_factorial_tendsto (gridLaw_rescale h hL) (pathRescale_continuous h L) hs hL.le
  exact runRisk_factorial_tendsto (gridLaw_rescale h hL) (pathRescale_continuous h L) hs
    zero_le_one hL.le

private theorem priceRiskMode_ge (r : Bool) (hs : 0 ≤ s) (hL : 0 < L)
    {m : ℕ} (hm : 0 < m) :
    (if r then priceU s else Budget.priceP s) * L ≤ priceRiskMode r s (L/m) m := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hd := div_pos hL hm'
  cases r
  · simpa only [priceRiskMode,Bool.false_eq_true,ite_false,mul_div_cancel₀ _ hm'.ne',
      one_mul,Real.one_rpow,div_one] using Budget.priceRisk_ge hs zero_le_one zero_le_one hd hm
  simpa only [priceRiskMode,ite_true,mul_div_cancel₀ _ hm'.ne',one_mul,Real.one_rpow,div_one]
    using runRisk_ge hs zero_le_one zero_le_one hd hm

private theorem priceRiskMode_near (r : Bool) (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ d L₀ : ℝ, 0 < d ∧ 0 < L₀ ∧ ∀ δ : ℝ, ∀ m : ℕ, 0 < δ → δ ≤ d → L₀ ≤ m*δ →
      priceRiskMode r s δ m ≤ ((if r then priceU s else Budget.priceP s) + ε) * (m*δ) := by
  cases r
  · exact Budget.priceRisk_near hs hε
  simpa only [priceRiskMode,ite_true,one_mul,Real.one_rpow,div_one] using
    runRisk_upper hs zero_le_one zero_le_one hε

theorem pathBest_integral_ge (h : IsBrownianReal W P) (r : Bool) (hs : 0 ≤ s) (hL : 0 < L) :
    (if r then priceU s else Budget.priceP s) * L ≤
      ∫ ω, pathBest r s (fun t => W t.toNNReal ω) L ∂P :=
  ge_of_tendsto' (pathBest_approx_tendsto h r hs hL) fun _ =>
    priceRiskMode_ge r hs hL (Nat.factorial_pos _)

/-- Both pricing schemes converge to their grid prices on arbitrary
real horizons, without any choice of optimizing partition. -/
theorem pathBest_tendsto (h : IsBrownianReal W P) (r : Bool) (hs : 0 ≤ s) :
    Tendsto (fun L : ℝ => (∫ ω, pathBest r s (fun t => W t.toNNReal ω) L ∂P)/L)
      atTop (𝓝 (if r then priceU s else Budget.priceP s)) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with L hL
    exact hy.trans_le ((le_div_iff₀ hL).mpr (pathBest_integral_ge h r hs hL))
  obtain ⟨z,hz,hzy⟩ := exists_between hy
  obtain ⟨d,L₀,hd,hL₀,hnear⟩ := priceRiskMode_near r hs (sub_pos.mpr hz)
  filter_upwards [eventually_ge_atTop L₀] with L hL
  have hpos := hL₀.trans_le hL
  refine lt_of_le_of_lt ((div_le_iff₀ hpos).mpr ?_) hzy
  refine le_of_tendsto (pathBest_approx_tendsto h r hs hpos) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L/d))]
    with n hn
  let m := (n+1).factorial
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hle : (n:ℝ) ≤ m := by exact_mod_cast (Nat.le_succ n).trans (Nat.self_le_factorial _)
  have h1 : L/m ≤ d := by
    rw [div_le_iff₀ hm,mul_comm]
    exact (div_le_iff₀ hd).mp (hn.trans hle)
  have he : (m:ℝ)*(L/m) = L := mul_div_cancel₀ _ hm.ne'
  have h2 := hnear _ m (div_pos hpos hm) h1 (by rwa [he])
  rwa [he,add_sub_cancel] at h2

end OracleCount.PseudoRegular
