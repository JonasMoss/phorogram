module
public import Penalised.FastScanPacking
public import Penalised.FastScanWindow
public import Penalised.ClockLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanBlocks
open MeasureTheory ProbabilityTheory Set Real OracleCount.Penalised.Local
open scoped NNReal

def hit (u s d : ℝ) : Set Path := {W | u * √d < |W (s+d) - W s|}

def scanConst := 64 * (4 * exp ((2*4)^2/2)) * (√(2*π))⁻¹

variable {u M a b : ℝ}

theorem wiener_local (hu : 2 ≤ u) (a q : ℝ) (ha : 0 ≤ a) (hq : 1 ≤ q) :
    wiener.real (scan (hit u) a (3*q) q) ≤ scanConst * u^3 * exp (-(u^2)/2) := by
  have hp : 0 < q := by linarith
  let B := fun t : ℝ≥0 => fun W : Path => (√q)⁻¹ * (W (a+q*t) - W a)
  have hb : IsPreBrownianReal B wiener := by
    simpa only [B, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal a ha,
      Real.coe_toNNReal q hp.le] using
      (wiener_brownian.shift a.toNNReal |>.smul
        (Real.toNNReal_pos.mpr hp).ne').toIsPreBrownianReal
  refine (measureReal_mono ?_).trans (ScanReflection.brownian_abs_window hb
    (fun t => by unfold B; fun_prop) (fun W => by unfold B; fun_prop) hu)
  rintro W ⟨s,d,hs,hd,he,hw⟩
  change u * √d < |W (s+d) - W s| at hw
  have hx : (s-a)/q ∈ Icc (0:ℝ) 3 :=
    ⟨by exact div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩
  have hy : (s+d-a)/q ∈ Icc (0:ℝ) 3 :=
    ⟨by exact div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩
  refine ⟨_,hx,_,hy,?_,?_⟩
  · rw [← sub_div]
    exact (le_div_iff₀ hp).mpr (by linarith)
  simp only [B, Real.coe_toNNReal _ hy.1, Real.coe_toNNReal _ hx.1,
    mul_div_cancel₀ _ hp.ne', add_sub_cancel, ← mul_sub, sub_sub_sub_cancel_right,
    abs_mul, abs_inv, abs_of_nonneg (sqrt_nonneg _), ← sub_div]
  rw [show s+d-s = d by ring, sqrt_div (by linarith), ← mul_div_assoc,
    inv_mul_eq_div]
  exact div_lt_div_of_pos_right hw (sqrt_pos.mpr hp)

theorem wiener_scan (hu : 2 ≤ u) (a h q : ℝ) (ha : 0 ≤ a) (hh : 0 < h) (hq : 1 ≤ q) :
    wiener.real (scan (hit u) a h q) ≤ h/q * (4*(scanConst*u^3*exp (-(u^2)/2))) := by
  have hp : 0 < u := by linarith
  exact dyadic_scan (by unfold scanConst; positivity) (wiener_local hu) a h q ha hh hq

private theorem hit_open (s d : ℝ) : IsOpen (hit u s d) :=
  isOpen_lt continuous_const (by fun_prop)

private theorem tile_meas_aux (m : MeasurableSpace Path)
    (h : ∀ s d, a ≤ s → s ≤ a+M^2 → 1 ≤ d → d ≤ M → MeasurableSet[m] (hit u s d)) :
    MeasurableSet[m] (tile (hit u) M a) := by
  let I := {p : ℝ × ℝ // a ≤ p.1 ∧ p.1 ≤ a+M^2 ∧ 1 ≤ p.2 ∧ p.2 ≤ M}
  let S := fun i : I => hit u i.val.1 i.val.2
  obtain ⟨T,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable S (fun i => hit_open _ _)
  have eq : tile (hit u) M a = ⋃ i, S i := by
    ext W
    constructor
    · rintro ⟨s,d,h1,h2,h3,h4,h5⟩
      exact mem_iUnion.mpr ⟨⟨(s,d),h1,h2,h3,h4⟩,h5⟩
    intro hw
    obtain ⟨⟨⟨s,d⟩,h1,h2,h3,h4⟩,hf⟩ := mem_iUnion.mp hw
    exact ⟨s,d,h1,h2,h3,h4,hf⟩
  rw [eq, ← he]
  exact MeasurableSet.biUnion ht fun i _ =>
    h _ _ i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2

theorem tile_meas (u M a : ℝ) : MeasurableSet (tile (hit u) M a) :=
  tile_meas_aux _ fun s d _ _ _ _ => (hit_open s d).measurableSet

private def future (b : ℝ) (W : Path) (t : ℝ≥0) := W (b.toNNReal+t : ℝ≥0) - W b.toNNReal
private def past (b : ℝ) (W : Path) (t : Iic b.toNNReal) := W t.val

theorem tile_indep (ha : 0 ≤ a) (hab : a+(M^2+M) ≤ b) (hm : 1 < M) :
    IndepSet (tile (hit u) M a) (tile (hit u) M b) wiener := by
  have hb : 0 ≤ b := by nlinarith
  have hi : IndepFun (future b) (past b) wiener :=
    wiener_brownian.toIsPreBrownianReal.indepFun_shift _
  refine (indepSet_iff_measure_inter_eq_mul (tile_meas ..) (tile_meas ..) _).mpr
    ((Indep_iff _ _ _).mp ((IndepFun_iff_Indep _ _ _).mp hi.symm) _ _ ?_ ?_)
  · let m := MeasurableSpace.comap (past b) inferInstance
    have hv (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ b) : Measurable[m] (fun W : Path => W t) := by
      let i : Iic b.toNNReal := ⟨⟨t, ht⟩, NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal b hb])⟩
      exact (measurable_pi_apply i).comp (show Measurable[m] (past b) from
        measurable_iff_comap_le.mpr le_rfl)
    refine tile_meas_aux m fun s d h1 h2 h3 h4 => ?_
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hv (s+d) (by linarith) (by linarith)).sub (hv s (by linarith) (by linarith))))
  let m := MeasurableSpace.comap (future b) inferInstance
  have hv (t : ℝ) (ht : b ≤ t) :
      Measurable[m] (fun W : Path => W t - W b) := by
    let i : ℝ≥0 := ⟨t-b,by linarith⟩
    have e : (fun W : Path => W t - W b) = fun W => future b W i := by
      ext W
      have eq : ((b.toNNReal+i : ℝ≥0) : ℝ) = t := by
        rw [NNReal.coe_add,Real.coe_toNNReal b hb]
        change b + (t-b) = t
        ring
      unfold future
      rw [eq,Real.coe_toNNReal b hb]
    rw [e]
    exact (measurable_pi_apply i).comp (show Measurable[m] (future b) from
      measurable_iff_comap_le.mpr le_rfl)
  refine tile_meas_aux m fun s d h1 h2 h3 h4 => ?_
  simpa only [hit, Function.comp_def, Pi.sub_apply, sub_sub_sub_cancel_right] using
    (measurableSet_lt (measurable_const (a := u*√d))
      (continuous_abs.measurable.comp ((hv (s+d) (by linarith)).sub (hv s h1))))

theorem tile_stationary (ha : 0 ≤ a) :
    wiener.real (tile (hit u) M a) = wiener.real (tile (hit u) M 0) := by
  have he := scaledPath_ae wiener_brownian ha zero_lt_one
  have hm := scaledPath_aemeasurable wiener_brownian ha zero_lt_one
  unfold Measure.real
  conv_rhs => rw [← scaledPath_map wiener_brownian ha zero_lt_one,
    Measure.map_apply_of_aemeasurable hm (tile_meas ..)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [he] with W hw
  have aux (s d : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) :
      scaledPath (fun t : ℝ≥0 => fun W : Path => W t) a 1 W ∈ hit u s d ↔
      W ∈ hit u (a+s) d := by
    have ht : 0 ≤ s+d := by linarith
    simp only [hit, mem_ofPred_eq, hw _ ht, hw _ hs, one_mul, Real.sqrt_one,
      div_one, sub_sub_sub_cancel_right, Real.coe_toNNReal _ (add_nonneg ha ht),
      Real.coe_toNNReal _ (add_nonneg ha hs), add_assoc]
  constructor
  · rintro ⟨s,d,h1,h2,h3,h4,h5⟩
    refine ⟨s-a,d,by linarith,by linarith,h3,h4,(aux _ _ (by linarith) h3).mpr ?_⟩
    rwa [add_sub_cancel]
  rintro ⟨s,d,h1,h2,h3,h4,h5⟩
  exact ⟨a+s,d,by linarith,by linarith,h3,h4,(aux _ _ h1 h3).mp h5⟩

open Filter Topology

/-- The only probabilistic input left here is the fixed compact scan limit. -/
theorem wiener_growing {L x : ℕ → ℝ} {J y : ℝ}
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hj : 0 < J)
    (compact : ∀ M : ℝ, 1 < M →
      Tendsto (fun n => wiener.real (tile (hit (√(threshold (L n) (x n) y))) M 0) /
        kernel (threshold (L n) (x n) y)) atTop (𝓝 (cStar * (1-1/M) * M^2))) :
    Tendsto (fun n => wiener.real (scan (hit (√(threshold (L n) (x n) y)))
      0 (horizon J (L n)) 1) / rare (x n)) atTop (𝓝 (cStar * J * rare y)) := by
  refine growing_scan (A := 4*scanConst) _ hL hx hs hj (by unfold scanConst; positivity)
    ?_ (fun _ _ _ _ _ => tile_meas ..) (fun _ _ _ _ h => tile_stationary h)
    (fun _ hm _ _ _ ha hab => tile_indep ha hab hm) compact
  filter_upwards [hL.eventually (eventually_gt_atTop 8),
    (threshold_ratio hL hs y).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with n hn ht
  have hp : 0 < L n := by linarith
  have hv : 4 ≤ threshold (L n) (x n) y := by linarith [(lt_div_iff₀ hp).mp ht]
  have hu : 2 ≤ √(threshold (L n) (x n) y) := by
    exact (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  intro a h q ha hh hq
  refine (wiener_scan hu a h q ha hh hq).trans_eq ?_
  rw [sq_sqrt (by linarith : 0 ≤ threshold (L n) (x n) y)]
  unfold kernel
  ring

end OracleCount.Penalised.Extreme.Fast.ScanBlocks
