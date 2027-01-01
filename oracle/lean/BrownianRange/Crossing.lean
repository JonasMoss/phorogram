module

public import BrownianRange.Top
public import Penalised.FastScanClock
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # The place and the time of the maximum, by first crossings on a time grid

Let U be the largest value of W_s - ds. On the grid kη let k be the first time with value at least m.
Given the past, the path after kη exceeds its value there by ε with chance e^{-2dε}. So U lies in
(m, m+ε) with chance at most 1 - e^{-2dε}, whatever k is. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)
open Penalised.Extreme.Fast.ScanGaussian (advance advance_meas)
open Penalised.Extreme.Fast.ScanUnique (pastPath pastPath_meas pastPath_eq pastPath_future)

variable {d d' m ε c η : ℝ} {W : Path} {k : ℕ}

/-- The value min(x,c), as a nonnegative extended number. -/
def trim (c x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (min x c)

theorem trim_mono (c : ℝ) : Monotone (trim c) := fun _ _ h =>
  ENNReal.ofReal_le_ofReal (min_le_min_right c h)

theorem trim_le (c x : ℝ) : trim c x ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (min_le_right _ _)

theorem trim_cont (c : ℝ) : Continuous (trim c) :=
  ENNReal.continuous_ofReal.comp (by fun_prop)

/-- The first grid time with value at least m is kη. -/
def Hits (d m η : ℝ) (k : ℕ) : Set Path :=
  {W | m ≤ W (k*η) - d*(k*η) ∧ ∀ i < k, W (i*η) - d*(i*η) < m}

theorem hits_meas (d m η : ℝ) (k : ℕ) : MeasurableSet (Hits d m η k) := by
  have h (t : ℝ) : Measurable fun W : Path => W t - d*t :=
    (ContinuousMap.measurable_eval t).sub_const _
  have e : Hits d m η k = {W | m ≤ W (k*η) - d*(k*η)} ∩
      ⋂ i : ℕ, ⋂ _ : i < k, {W | W (i*η) - d*(i*η) < m} := by
    ext W; simp [Hits]
  rw [e]
  exact (measurableSet_le measurable_const (h _)).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => measurableSet_lt (h _) measurable_const)

theorem hits_past (hη : 0 ≤ η) : pastPath (k*η) W ∈ Hits d m η k ↔ W ∈ Hits d m η k := by
  have h (i : ℕ) (hi : i ≤ k) : pastPath (k*η) W (i*η) = W (i*η) :=
    pastPath_eq W ⟨by positivity, by gcongr⟩
  unfold Hits
  simp only [mem_ofPred_eq, h k le_rfl]
  refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
  rw [h i hi.le]

/-- Given a first crossing at kη the maximum is below m+ε with chance at most 1 - e^{-2dε}. -/
theorem hits_step (hd : 0 < d) (hη : 0 ≤ η) (hε : 0 ≤ ε) :
    wiener (Hits d m η k ∩ {W | up d W < m+ε}) ≤
      ENNReal.ofReal (1 - exp (-(2*d*ε))) * wiener (Hits d m η k) := by
  have ht : 0 ≤ k*η := by positivity
  have hU : MeasurableSet {W | up d W < ε} := measurableSet_lt (up_meas d) measurable_const
  have h1 : wiener (Hits d m η k ∩ {W | up d W < m+ε}) ≤
      wiener ((fun W => (pastPath (k*η) W, advance (k*η) W)) ⁻¹' (Hits d m η k ×ˢ {W | up d W < ε})) := by
    refine measure_mono_ae ?_
    filter_upwards [upE_finite hd] with W hW h
    obtain ⟨h2, h3⟩ := h
    refine ⟨(hits_past hη).2 h2, ?_⟩
    have h4 := h2.1
    have h3 : up d W < m+ε := h3
    refine (up_le (a := up d W - (W (k*η) - d*(k*η))) (sub_nonneg.2 (le_up hW ht)) fun s hs => ?_).trans_lt
      (by linarith)
    have := le_up hW (add_nonneg ht hs)
    simp only [advance, ContinuousMap.coe_mk, max_eq_left hs]
    linarith
  have hl := pastPath_future ht
  refine h1.trans ?_
  rw [← Measure.map_apply_of_aemeasurable hl.aemeasurable ((hits_meas ..).prod hU), hl.map_eq,
    Measure.prod_prod, Measure.map_apply (pastPath_meas _) (hits_meas ..), mul_comm]
  refine mul_le_mul' (up_lt hd hε) (le_of_eq ?_)
  congr 1
  ext W; exact hits_past hη

/-- The sum over the possible crossing times. -/
def scan (d m η c : ℝ) (W : Path) : ℝ≥0∞ :=
  ∑' k : ℕ, (Hits d m η k).indicator (fun _ => trim c (2*m*(k*η))) W

theorem scan_meas (d m η c : ℝ) : Measurable (scan d m η c) :=
  Measurable.tsum fun k => measurable_const.indicator (hits_meas ..)

theorem scan_none (h : ∀ k : ℕ, W (k*η) - d*(k*η) < m) : scan d m η c W = 0 :=
  tsum_eq_zero_iff.2 fun k => indicator_of_notMem (fun hk => (hk.1.trans_lt (h k)).false) _

theorem scan_some (h : ∃ k : ℕ, m ≤ W (k*η) - d*(k*η)) :
    ∃ k : ℕ, W ∈ Hits d m η k ∧ scan d m η c W = trim c (2*m*(k*η)) := by
  classical
  refine ⟨Nat.find h, ⟨Nat.find_spec h, fun i hi => not_le.1 (Nat.find_min h hi)⟩, ?_⟩
  have hk : W ∈ Hits d m η (Nat.find h) :=
    ⟨Nat.find_spec h, fun i hi => not_le.1 (Nat.find_min h hi)⟩
  unfold scan
  rw [tsum_eq_single (Nat.find h), indicator_of_mem hk]
  intro j hj
  refine indicator_of_notMem (fun hj2 => ?_) _
  rcases hj.lt_or_gt with h1 | h1
  · exact (hj2.1.trans_lt (hk.2 j h1)).false
  · exact (hk.1.trans_lt (hj2.2 _ h1)).false

theorem scan_le (d m η c : ℝ) (W : Path) : scan d m η c W ≤ ENNReal.ofReal c := by
  by_cases h : ∃ k : ℕ, m ≤ W (k*η) - d*(k*η)
  · obtain ⟨k, _, hk⟩ := scan_some (c := c) h
    rw [hk]; exact trim_le _ _
  · push Not at h; rw [scan_none h]; exact zero_le

theorem scan_step (hd : 0 < d) (hη : 0 ≤ η) (hε : 0 ≤ ε) (c : ℝ) :
    ∫⁻ W in {W | up d W < m+ε}, scan d m η c W ∂wiener ≤
      ENNReal.ofReal (1 - exp (-(2*d*ε))) * ∫⁻ W, scan d m η c W ∂wiener := by
  have hm (k : ℕ) : Measurable ((Hits d m η k).indicator fun _ => trim c (2*m*(k*η))) :=
    measurable_const.indicator (hits_meas ..)
  unfold scan
  rw [lintegral_tsum fun k => (hm k).aemeasurable, lintegral_tsum fun k => (hm k).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [lintegral_indicator_const (hits_meas ..), lintegral_indicator_const (hits_meas ..),
    Measure.restrict_apply (hits_meas ..)]
  exact (mul_le_mul_right (hits_step hd hη hε) _).trans_eq (mul_left_comm _ _ _)

/-- The slope d' ≥ d shows the time: a crossing of m at time t gives d' - d ≤ (m - U')/t. -/
theorem scan_ge (hdd : d < d') (hη : 0 ≤ η) (hm : 0 ≤ m) (hW : upE d' W ≠ ∞)
    (h : ∃ k : ℕ, m ≤ W (k*η) - d*(k*η)) :
    trim c (2*m*((m - up d' W)/(d'-d))) ≤ scan d m η c W := by
  obtain ⟨k, hk, he⟩ := scan_some (c := c) h
  rw [he]
  refine trim_mono c (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [div_le_iff₀ (sub_pos.2 hdd)]
  have h1 := le_up hW (show (0:ℝ) ≤ k*η by positivity)
  have h2 := hk.1
  linarith

/-- The mesh 1/(j+1). -/
def mesh (j : ℕ) : ℝ := 1/((j:ℝ)+1)

theorem mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh; positivity

theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- A value above m is seen on every fine grid, not much later. -/
theorem grid_sees {t : ℝ} (ht : 0 ≤ t) (h : m < W t - d*t) :
    ∀ᶠ j : ℕ in atTop, ∃ k : ℕ, m ≤ W (k*mesh j) - d*(k*mesh j) ∧ k*mesh j ≤ t + mesh j := by
  have h1 : Tendsto (fun j : ℕ => (⌈t/mesh j⌉₊:ℝ)*mesh j) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using mesh_tendsto.const_add t) (fun j => ?_) fun j => ?_
    · exact (div_le_iff₀ (mesh_pos j)).1 (Nat.le_ceil _)
    · have := (Nat.ceil_lt_add_one (div_nonneg ht (mesh_pos j).le)).le
      have := mul_le_mul_of_nonneg_right this (mesh_pos j).le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ (mesh_pos j).ne'] at this
  have h2 : Tendsto (fun s => W s - d*s) (𝓝 t) (𝓝 (W t - d*t)) :=
    (W.continuous.sub (by fun_prop)).tendsto t
  filter_upwards [(h2.comp h1).eventually_const_lt h] with j hj
  refine ⟨_, hj.le, ?_⟩
  have := (Nat.ceil_lt_add_one (div_nonneg ht (mesh_pos j).le)).le
  have := mul_le_mul_of_nonneg_right this (mesh_pos j).le
  rwa [add_mul, one_mul, div_mul_cancel₀ _ (mesh_pos j).ne'] at this

/-- The level m+ε is reached. -/
abbrev Reach (d m : ℝ) : Set Path := {W | ∃ s : ℝ≥0, m ≤ W s - d*s}

theorem scan_limsup (hm : 0 < m) (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (h : m+ε ≤ W t - d*t) :
    limsup (fun j => scan d m (mesh j) c W) atTop ≤ trim c (2*(m+ε)*t) := by
  have h1 : Tendsto (fun j => trim c (2*m*(t + mesh j))) atTop (𝓝 (trim c (2*m*t))) := by
    have : Tendsto (fun j => 2*m*(t + mesh j)) atTop (𝓝 (2*m*t)) := by
      simpa using (mesh_tendsto.const_add t).const_mul (2*m)
    exact ((trim_cont c).tendsto _).comp this
  refine le_trans ?_ (trim_mono c (show 2*m*t ≤ 2*(m+ε)*t by gcongr; linarith))
  rw [← h1.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [grid_sees (m := m) ht (by linarith : m < W t - d*t)] with j ⟨k, hk, hkt⟩
  obtain ⟨i, hi, he⟩ := scan_some (c := c) ⟨k, hk⟩
  rw [he]
  refine trim_mono c (mul_le_mul_of_nonneg_left (le_trans ?_ hkt) (by positivity))
  have := (mesh_pos j).le
  have hik : i ≤ k := by
    by_contra hc
    exact (hk.trans_lt (hi.2 k (not_le.1 hc))).false
  gcongr

/-- **One step in the level.** Here τ is any time at which the level m+ε is reached. -/
theorem level_step (hd : 0 < d) (hdd : d < d') (hm : 0 < m) (hε : 0 < ε) {τ : Path → ℝ}
    (hτ : ∀ᵐ W : Path ∂wiener, W ∈ Reach d (m+ε) → 0 ≤ τ W ∧ m+ε ≤ W (τ W) - d*τ W)
    (hB : MeasurableSet (Reach d (m+ε))) (c : ℝ) :
    ∫⁻ W in {W | m < up d W ∧ up d W < m+ε}, trim c (2*m*((m - up d' W)/(d'-d))) ∂wiener ≤
      ENNReal.ofReal (1 - exp (-(2*d*ε))) *
        (∫⁻ W in Reach d (m+ε), trim c (2*(m+ε)*τ W) ∂wiener +
          ENNReal.ofReal c * wiener ({W | m ≤ up d W} \ Reach d (m+ε))) := by
  have hA : MeasurableSet {W | m < up d W ∧ up d W < m+ε} :=
    (measurableSet_lt measurable_const (up_meas d)).inter (measurableSet_lt (up_meas d) measurable_const)
  have hU : MeasurableSet {W | up d W < m+ε} := measurableSet_lt (up_meas d) measurable_const
  have hC : MeasurableSet ({W | m ≤ up d W} \ Reach d (m+ε)) :=
    (measurableSet_le measurable_const (up_meas d)).diff hB
  set θ := ENNReal.ofReal (1 - exp (-(2*d*ε)))
  let f (j : ℕ) : Path → ℝ≥0∞ := {W | up d W < m+ε}.indicator (scan d m (mesh j) c)
  have hf (j) : Measurable (f j) := (scan_meas ..).indicator hU
  calc _ ≤ ∫⁻ W, liminf (fun j => f j W) atTop ∂wiener := by
        rw [← lintegral_indicator hA]
        refine lintegral_mono_ae ?_
        filter_upwards [upE_finite (hd.trans hdd)] with W hW'
        by_cases h : W ∈ {W | m < up d W ∧ up d W < m+ε}
        · rw [indicator_of_mem h]
          obtain ⟨s, hs⟩ := exists_up hm.le h.1
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [grid_sees s.2 hs] with j ⟨k, hk, _⟩
          simp only [f]
          rw [indicator_of_mem (show W ∈ {W | up d W < m+ε} from h.2)]
          exact scan_ge hdd (mesh_pos j).le hm.le hW' ⟨k, hk⟩
        · rw [indicator_of_notMem h]; exact zero_le
    _ ≤ liminf (fun j => ∫⁻ W, f j W ∂wiener) atTop := lintegral_liminf_le hf
    _ ≤ liminf (fun j => θ * ∫⁻ W, scan d m (mesh j) c W ∂wiener) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
        simp only [f]
        rw [lintegral_indicator hU]
        exact scan_step hd (mesh_pos j).le hε.le c
    _ ≤ limsup (fun j => θ * ∫⁻ W, scan d m (mesh j) c W ∂wiener) atTop := liminf_le_limsup
    _ = θ * limsup (fun j => ∫⁻ W, scan d m (mesh j) c W ∂wiener) atTop :=
        ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top
    _ ≤ θ * ∫⁻ W, limsup (fun j => scan d m (mesh j) c W) atTop ∂wiener := by
        refine mul_le_mul_right ?_ _
        exact limsup_lintegral_le (fun _ => ENNReal.ofReal c) (fun j => scan_meas ..)
          (fun j => Eventually.of_forall fun W => scan_le ..) (by simp)
    _ ≤ θ * ∫⁻ W, ((Reach d (m+ε)).indicator (fun W => trim c (2*(m+ε)*τ W)) W +
          ({W | m ≤ up d W} \ Reach d (m+ε)).indicator (fun _ => ENNReal.ofReal c) W) ∂wiener := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [upE_finite hd, hτ] with W hW hW2
        by_cases h : W ∈ Reach d (m+ε)
        · rw [indicator_of_mem h]
          exact (scan_limsup hm hε (hW2 h).1 (hW2 h).2).trans le_self_add
        · rw [indicator_of_notMem h, zero_add]
          by_cases h2 : m ≤ up d W
          · rw [indicator_of_mem (show W ∈ {W | m ≤ up d W} \ Reach d (m+ε) from ⟨h2, h⟩)]
            exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun j => scan_le ..)
          · refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun j => ?_)
            rw [scan_none fun k => ?_]
            · exact zero_le
            · exact (le_up hW (mul_nonneg (Nat.cast_nonneg k) (mesh_pos j).le)).trans_lt (not_le.1 h2)
    _ = _ := by
        rw [lintegral_add_right _ (measurable_const.indicator hC), lintegral_indicator hB,
          lintegral_indicator_const hC]

end OracleCount.BrownianRange
