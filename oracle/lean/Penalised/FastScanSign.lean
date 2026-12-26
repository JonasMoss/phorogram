module
public import Penalised.FastScanCollision
public import Penalised.FastScanWiener
import Mathlib.Tactic

/-! Passing from a single orientation to the absolute compact scan. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCompact
open MeasureTheory ProbabilityTheory Real Filter Topology Set
open OracleCount.Penalised.Local ScanCover ScanGrid ScanBlocks

def signed (p M u : ℝ) : Set Path :=
  {W | ∃ s d : ℝ, 0 ≤ s ∧ s ≤ M^2 ∧ 1 ≤ d ∧ d ≤ M ∧
    u*√d < p*(W (s+d)-W s)}

theorem signed_meas (p M u : ℝ) : MeasurableSet (signed p M u) := by
  refine IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr ?_)
  rintro W ⟨s,d,hs,hs',hd,hd',he⟩
  exact ⟨{X : Path | u*√d < p*(X (s+d)-X s)}, fun X hx =>
    ⟨s,d,hs,hs',hd,hd',hx⟩, isOpen_lt continuous_const (by fun_prop), he⟩

theorem symmetry (M u : ℝ) :
    wiener.real (signed (-1) M u) = wiener.real (signed 1 M u) := by
  have h := wiener_brownian.neg
  have hm := scaledPath_aemeasurable h (le_refl 0) zero_lt_one
  unfold Measure.real
  conv_rhs => rw [← scaledPath_map h (le_refl 0) zero_lt_one,
    Measure.map_apply_of_aemeasurable hm (signed_meas ..)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [scaledPath_ae h (le_refl 0) zero_lt_one] with W hw
  have aux (s d : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) :
      u*√d < -1*(W (s+d)-W s) ↔
      u*√d < 1*(scaledPath (-(fun t : NNReal => fun W : Path => W t)) 0 1 W (s+d) -
        scaledPath (-(fun t : NNReal => fun W : Path => W t)) 0 1 W s) := by
    have ht : 0 ≤ s+d := by linarith
    rw [hw _ ht,hw _ hs]
    simp only [one_mul,zero_add,Pi.neg_apply,sqrt_one, div_one,Real.coe_toNNReal _ ht,
      Real.coe_toNNReal _ hs]
    ring_nf
  constructor
  · rintro ⟨s,d,hs,hs',hd,hd',he⟩
    exact ⟨s,d,hs,hs',hd,hd',(aux s d hs hd).mp he⟩
  rintro ⟨s,d,hs,hs',hd,hd',he⟩
  exact ⟨s,d,hs,hs',hd,hd',(aux s d hs hd).mpr he⟩

theorem unsigned (M u : ℝ) :
    tile (hit u) M 0 = signed 1 M u ∪ signed (-1) M u := by
  ext W
  constructor
  · rintro ⟨s,d,hs,hs',hd,hd',he⟩
    rw [zero_add] at hs'
    change u * √d < |W (s+d) - W s| at he
    rcases lt_abs.mp he with h|h
    · exact Or.inl ⟨s,d,hs,hs',hd,hd',by simpa using h⟩
    exact Or.inr ⟨s,d,hs,hs',hd,hd',by simpa using h⟩
  rintro (⟨s,d,hs,hs',hd,hd',he⟩|⟨s,d,hs,hs',hd,hd',he⟩)
  · refine ⟨s,d,hs,by simpa,hd,hd',?_⟩
    change u * √d < |W (s+d) - W s|
    exact lt_abs.mpr (Or.inl (by simpa using he))
  refine ⟨s,d,hs,by simpa,hd,hd',?_⟩
  change u * √d < |W (s+d) - W s|
  exact lt_abs.mpr (Or.inr (by simpa using he))

theorem collision_sub (M u : ℝ) :
    signed 1 M u ∩ signed (-1) M u ⊆
      collision (M^2+M) u 1 (-1) (gap (M^2+M) u) := by
  rintro W ⟨⟨s,d,hs,hs',hd,hd',he⟩,⟨t,b,ht,ht',hb,hb',hf⟩⟩
  exact ⟨s,s+d,t,t+b,hs,by linarith,by linarith,ht,by linarith,by linarith,
    Or.inl (by norm_num),by simpa using he,by simpa using hf⟩

def scale (u : ℝ) := prefactor u * u^4

theorem scale_pos {u : ℝ} (hu : 0 < u) : 0 < scale u :=
  mul_pos (prefactor_pos hu) (by positivity)

theorem two_sided {M : ℝ} (hm : 1 < M)
    (h : Tendsto (fun u => wiener.real (signed 1 M u)/scale u)
      atTop (𝓝 (M^2*(1-1/M)/4))) :
    Tendsto (fun u => wiener.real (tile (hit u) M 0)/scale u)
      atTop (𝓝 (M^2*(1-1/M)/2)) := by
  have hd : Tendsto (fun u => wiener.real (signed 1 M u ∩ signed (-1) M u) / scale u)
      atTop (𝓝 0) := by
    have ht := (collision_limit (show 0 ≤ M^2+M by nlinarith)
      (show (1:ℝ)^2 = 1 by norm_num) (show (-1:ℝ)^2 = 1 by norm_num)).div_atTop
        (tendsto_pow_atTop (by decide : 4 ≠ 0) (α := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
      exact div_nonneg measureReal_nonneg (scale_pos hu).le
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    rw [scale,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (measureReal_mono (collision_sub M u)) (prefactor_pos hu).le) (by positivity)
  have hl := (h.add h).sub hd
  rw [show M^2*(1-1/M)/4 + M^2*(1-1/M)/4 - 0 = M^2*(1-1/M)/2 by ring] at hl
  apply hl.congr
  intro u
  have he := measureReal_union_add_inter₀ (μ := wiener) (s := signed 1 M u)
    (signed_meas (-1) M u).nullMeasurableSet
  rw [unsigned,← add_div,← sub_div]
  rw [symmetry M u] at he
  congr 1
  linarith


theorem kernel_transfer {M : ℝ} (hm : 1 < M)
    (h : Tendsto (fun u => wiener.real (signed 1 M u)/scale u)
      atTop (𝓝 (M^2*(1-1/M)/4))) {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) :
    Tendsto (fun n => wiener.real (tile (hit (√(v n))) M 0) / kernel (v n))
      atTop (𝓝 (cStar * (1-1/M) * M^2)) := by
  have hl := ((two_sided hm h).comp (tendsto_sqrt_atTop.comp hv)).div_const (√(2*π))
  rw [show M^2*(1-1/M)/2/√(2*π) = cStar * (1-1/M) * M^2 by unfold cStar; ring] at hl
  refine hl.congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,scale,prefactor,kernel,sq_sqrt hn.le]
  have hp := sqrt_pos.mpr hn
  field_simp

end OracleCount.Penalised.Extreme.Fast.ScanCompact
