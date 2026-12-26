module
public import Penalised.FastScanJoin
import Mathlib.Tactic

/-! Nonnegative kernels in physical coordinates for integrating over a
random minimum. The time parameter of the local minimum ranges over
the open interval, so a fixed observation time carries no atom. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanBarrier
open MeasureTheory Filter Topology Set Real ScanPassage ScanMesh

def K (t a b m : ℝ) : ENNReal :=
  if m < min a b then ENNReal.ofReal (killed t (a-m) (b-m)) else 0
def H (t a m : ℝ) : ENNReal :=
  if m < a then ENNReal.ofReal (first t (a-m)) else 0
def q (t a b m : ℝ) : ENNReal :=
  if m < min a b then ENNReal.ofReal (2 * first t (a+b-2*m)) else 0

variable {t a b m : ℝ}

theorem K_symm (t a b m : ℝ) : K t a b m = K t b a m := by
  unfold K killed phi
  rw [min_comm,sub_sq_comm (a-m) (b-m),add_comm (a-m) (b-m)]

theorem q_integral (ht : 0 < t) (a b m : ℝ) :
    (∫⁻ s in Ioo 0 t, 2 * H s a m * H (t-s) b m) = q t a b m := by
  by_cases hm : m < min a b
  · obtain ⟨ha,hb⟩ := lt_min_iff.mp hm
    have ha' := sub_pos.mpr ha
    have hb' := sub_pos.mpr hb
    let F := fun s => 2 * (first s (a-m)*first (t-s) (b-m))
    have hInt : IntegrableOn F (Ioo 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
        (integral_exists ht ha' hb')).const_mul 2
    have h₁ (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 ≤ first s (a-m) :=
      (ScanEntrance.first_positive hs.1 ha').le
    have h₂ (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 ≤ first (t-s) (b-m) :=
      (ScanEntrance.first_positive (sub_pos.mpr hs.2) hb').le
    have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] F :=
      (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
        mul_nonneg zero_le_two (mul_nonneg (h₁ s hs) (h₂ s hs))
    calc
      _ = ∫⁻ s in Ioo 0 t, ENNReal.ofReal (F s) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        simp only [H,ite_eq_left ha,ite_eq_left hb,F,ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul (h₁ s hs),ENNReal.ofReal_ofNat,mul_assoc]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hInt hn,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le ht.le]
        unfold F
        rw [intervalIntegral.integral_const_mul,convolution ht ha' hb',
          show a-m+(b-m) = a+b-2*m by ring,q,ite_eq_left hm]
  rw [q,ite_eq_right hm]
  by_cases ha : m < a
  · have hb : ¬m < b := fun h => hm (lt_min ha h)
    simp [H,hb]
  simp [H,ha]

private def depth (t a b u : ℝ) := 2*first t (a+b+2*u)

private theorem shift_derivative (t a b u : ℝ) :
    HasDerivAt (fun y => killed t (a+y) (b+y)) (depth t a b u) u := by
  have h := (barrier_deriv t a b (-u)).comp u (hasDerivAt_id' u).neg
  simp only [Function.comp_def,sub_neg_eq_add,mul_neg] at h
  unfold depth
  convert h using 1
  ring

private theorem depth_nonneg (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) {u : ℝ}
    (hu : 0 < u) : 0 ≤ depth t a b u :=
  mul_nonneg zero_le_two (ScanEntrance.first_positive ht (by linarith)).le

private theorem boundary (t a b : ℝ) :
    killed t (a-min a b+0) (b-min a b+0) = 0 := by
  rcases le_total a b with h|h
  · simp [min_eq_left h,killed]
  simp [min_eq_right h,killed,phi,sub_sq_comm b a]

theorem q_mass (ht : 0 < t) (a b : ℝ) :
    (∫⁻ m, q t a b m) = ENNReal.ofReal (phi t (b-a)) := by
  let d := min a b
  let F := depth t (a-d) (b-d)
  have h₁ (u : ℝ) (hu : u ∈ Ioi 0) : 0 ≤ F u :=
    depth_nonneg ht (sub_nonneg.mpr (min_le_left ..)) (sub_nonneg.mpr (min_le_right ..)) hu
  have h₂ (u : ℝ) (_ : u ∈ Ici 0) := shift_derivative t (a-d) (b-d) u
  have h₃ := shift_limit ht (a-d) (b-d)
  have hi := integrableOn_Ioi_deriv_of_nonneg' h₂ h₁ h₃
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' h₂ h₁ h₃
  rw [show killed t (a-d+0) (b-d+0) = 0 from boundary ..,sub_zero,sub_sub_sub_cancel_right] at he
  rw [← lintegral_sub_left_eq_self (q t a b) d,← he,
    ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioi).mono h₁),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun u => ?_
  by_cases hu : 0 < u
  · rw [indicator_of_mem (show u ∈ Ioi 0 from hu),q,ite_eq_left (show d-u < min a b by
      change d-u < d;linarith)]
    unfold depth
    rw [show a+b-2*(d-u) = a-d+(b-d)+2*u by ring]
  rw [indicator_of_notMem (show u ∉ Ioi 0 from hu),q,
    ite_eq_right (show ¬d-u < min a b by change ¬ d-u < d;linarith)]


theorem q_tail (ht : 0 < t) (a b m : ℝ) :
    (∫⁻ u in Ioi m, q t a b u) = K t a b m := by
  let d := min a b
  let F := fun u => 2 * first t (a+b-2*u)
  have eq : q t a b = (Iio d).indicator (fun u => ENNReal.ofReal (F u)) := by
    ext u
    simp [indicator,d,F,q]
  rw [eq, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,K]
  split_ifs with h
  · have hc : Continuous F := by unfold F first phi; fun_prop
    have hi : IntegrableOn F (Ioo m d) := (intervalIntegrable_iff_integrableOn_Ioo_of_le h.le).mp
      (hc.intervalIntegrable m d)
    have hn : 0 ≤ᵐ[volume.restrict (Ioo m d)] F := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := m) (b := d))] with x hx
      obtain ⟨ha,hb⟩ := lt_min_iff.mp hx.2
      exact mul_nonneg zero_le_two (ScanEntrance.first_positive ht (by linarith)).le
    have hd (u : ℝ) (_ : u ∈ uIcc m d) :
        HasDerivAt (fun v => -killed t (a-v) (b-v)) (F u) u := by
      simpa only [F,neg_mul,neg_neg,Pi.neg_def] using (barrier_deriv t a b u).neg
    have hb : killed t (a-d) (b-d) = 0 := by simpa only [add_zero] using boundary t a b
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le h.le,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hc.intervalIntegrable m d),hb,neg_zero,zero_sub,neg_neg]
  rw [Ioo_eq_empty_of_le (le_of_not_gt h)]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {u v w y : Ω → ℝ}
@[fun_prop]
theorem K_meas (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) (hy : Measurable y) :
    Measurable (fun x => K (u x) (v x) (w x) (y x)) := by
  unfold K killed phi
  refine Measurable.ite (measurableSet_lt hy (hv.min hw)) ?_ measurable_const
  fun_prop

@[fun_prop]
theorem H_meas (hu : Measurable u) (hv : Measurable v) (hy : Measurable y) :
    Measurable (fun x => H (u x) (v x) (y x)) := by
  unfold H first phi
  refine Measurable.ite (measurableSet_lt hy hv) ?_ measurable_const
  fun_prop

@[fun_prop]
theorem q_meas (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) (hy : Measurable y) :
    Measurable (fun x => q (u x) (v x) (w x) (y x)) := by
  unfold q first phi
  refine Measurable.ite (measurableSet_lt hy (hv.min hw)) ?_ measurable_const
  fun_prop

end OracleCount.Penalised.Extreme.Fast.ScanBarrier
