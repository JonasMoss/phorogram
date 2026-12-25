module

public import TameBins.CriticalInterface
import Mathlib.Tactic

/-!
# Cells far out on an arm

On a live arm with a finite limit of `drop`, the function `ψ` is nearly constant on a cell and the
order of `f` is nearly one (`cell_near`). This gives `cell_shape`, `cell_flat` and `cell_size`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open OracleCount OracleCount.LineCount TameBins.Sparse.Ends
open TameBins.Exhaust (Nice)

namespace CritShape

variable {f g : ℝ → ℝ} {e : End} {a p u v w s ε : ℝ}

/-! ### The cell as an image -/

theorem step_pos : 0 < step := half_pos (Real.log_pos (by norm_num))

theorem exp_step : Real.exp step = √2 := by
  rw [step, Real.exp_half, Real.exp_log two_pos]

theorem cell_eq (e : End) (v : ℝ) :
    Icc (cellLeft e v) (cellLeft e v + cellLen e v) = e.pt '' Icc v (v + step) := by
  have h0 : cellLeft e v + cellLen e v = max (e.pt v) (e.pt (v + step)) := by
    rw [cellLeft, cellLen]
    rcases le_total (e.pt v) (e.pt (v + step)) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
  rw [h0, ← uIcc_of_le (show v ≤ v + step by linarith [step_pos])]
  refine Subset.antisymm (intermediate_value_uIcc e.continuous_pt.continuousOn) ?_
  rcases e.continuous_pt.strictMono_of_inj e.injective_pt with h | h
  · exact h.monotone.image_uIcc_subset
  · exact h.antitone.image_uIcc_subset

theorem cellLen_pos (e : End) (v : ℝ) : 0 < cellLen e v :=
  abs_pos.2 (sub_ne_zero.2 (e.injective_pt.ne (by linarith [step_pos])))

theorem integral_strip (e : End) (g : ℝ → ℝ) (h : v ≤ w) :
    ∫ x in strip e v w, g x = ∫ u in v..w, e.psi g u := by
  rw [strip, e.setIntegral_slice measurableSet_Ico, intervalIntegral.integral_of_le h,
    integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

theorem integral_cell (e : End) (g : ℝ → ℝ) (v : ℝ) :
    ∫ x in cellLeft e v..cellLeft e v + cellLen e v, g x = ∫ u in v..v + step, e.psi g u := by
  rw [intervalIntegral.integral_of_le (by linarith [cellLen_pos e v]), ← integral_Icc_eq_integral_Ioc,
    cell_eq, e.setIntegral_slice measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [step_pos])]

/-! ### `f` on an arm -/

/-- The order of `f` at the place `u` of an arm. -/
def ord (f : ℝ → ℝ) (e : End) (u : ℝ) : ℝ := order f (fun x => |x - e.z|) (e.pt u)

theorem deriv_pt (hn : Nice f (e.arm a)) (hs : Falls f e a) (hu : a < u) :
    deriv f (e.pt u) = -(e.σ * (ord f e u * e.psi f u)) / Real.exp (e.ρ * u) ^ 2 := by
  have hx : e.pt u ∈ e.arm a := mem_image_of_mem _ hu
  have h3 : |deriv f (e.pt u)| = -(e.σ * deriv f (e.pt u)) := by
    rw [← abs_of_neg (hs _ hx), abs_mul, e.abs_dir, one_mul]
  have h4 := (hn.pos _ hx).ne'
  have h5 := (Real.exp_pos (e.ρ * u)).ne'
  rw [ord, order, e.dist_pt, h3, End.psi]
  field_simp
  linear_combination (-deriv f (e.pt u)) * e.sq_dir

theorem psi_rate (hn : Nice f (e.arm a)) (hu : a < u) :
    e.psi (TameBins.rate f) u = e.psi f u ^ (2 / 3 : ℝ) * ord f e u ^ (1 / 3 : ℝ) := by
  have hf := hn.pos _ (mem_image_of_mem e.pt hu)
  have ht := Real.exp_pos (e.ρ * u)
  rw [ord, order, e.dist_pt, End.psi, End.psi, TameBins.rate]
  set t := Real.exp (e.ρ * u)
  set y := f (e.pt u)
  set d := |deriv f (e.pt u)|
  have hd : 0 ≤ d := abs_nonneg _
  have h1 : t = (t ^ 3) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  have h2 : (t * y) ^ (2 / 3 : ℝ) = ((t * y) ^ 2) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [h2, ← Real.mul_rpow (by positivity) (by positivity)]
  nth_rewrite 1 [h1]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

theorem psi_pos (hn : Nice f (e.arm a)) (hu : a < u) : 0 < e.psi f u :=
  mul_pos (Real.exp_pos _) (hn.pos _ (mem_image_of_mem _ hu))

theorem continuousOn_psi (hg : ContinuousOn g (e.arm a)) : ContinuousOn (e.psi g) (Ioi a) := by
  have h1 : ContinuousOn (fun u => g (e.pt u)) (Ioi a) :=
    hg.comp e.continuous_pt.continuousOn fun u hu => mem_image_of_mem _ hu
  exact (by fun_prop : Continuous fun u => Real.exp (e.ρ * u)).continuousOn.mul h1

theorem continuousOn_rate (hn : Nice f (e.arm a)) : ContinuousOn (TameBins.rate f) (e.arm a) :=
  (hn.smooth.continuousOn.mul (hn.continuousOn_deriv (e.isOpen_arm a)).abs).rpow_const
    fun _ _ => .inr (by norm_num)

/-! ### `ψ` is nearly constant on a far cell -/

/-- `ψ` and the order on a far cell. -/
theorem cell_near (hi : Integrable f) (h : Live f e) (hL : HasLim f e (p : EReal)) (hε : 0 < ε) :
    ∀ᶠ v in atTop, ∀ u ∈ Icc v (v + step),
      e.psi f u ≤ e.psi f v ∧ (1 - ε) * e.psi f v ≤ e.psi f u ∧ |ord f e u - 1| ≤ ε := by
  obtain ⟨-, a, ha, hn, hs⟩ := h
  have hp : (1 : EReal) ≤ p := one_le_lim hi hn hs hL
  have hp1 : 1 ≤ p := by exact_mod_cast hp
  have h1 := rpow_antitone (α := 0) hn hs hL (by exact_mod_cast (by linarith : (0 : ℝ) < p))
  have h2 := rpow_monotone (α := p + 1) hn hs hL (by exact_mod_cast (by linarith : p < p + 1))
  obtain ⟨b₁, h1⟩ := h1.exists
  obtain ⟨b₂, h2⟩ := h2.exists
  -- the ratio of the end points
  have h3 : Tendsto (fun v : ℝ => (v / (v + step)) ^ (p + 1)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun v : ℝ => 1 - step / (v + step)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        tendsto_id))
    have h5 := (h4.congr' (f₂ := fun v => v / (v + step)) (by
      filter_upwards [eventually_gt_atTop 0] with v hv
      have := step_pos
      field_simp; ring)).rpow_const (p := p + 1) (.inl (by norm_num))
    simpa using h5
  -- the order
  have hd : Tendsto (drop f e) atTop (𝓝 p) := EReal.tendsto_coe.1 hL
  have h6 : Tendsto (fun u => e.ρ * (drop f e u / u)) atTop (𝓝 0) := by
    simpa using (hd.div_atTop tendsto_id).const_mul e.ρ
  obtain ⟨b₃, h7⟩ := eventually_atTop.1 (h6.eventually (Metric.closedBall_mem_nhds _ hε))
  filter_upwards [eventually_ge_atTop b₁, eventually_ge_atTop b₂, eventually_ge_atTop b₃,
    eventually_gt_atTop 0, eventually_gt_atTop a, h3.eventually_const_le (by linarith : 1 - ε < 1)]
    with v k1 k2 k3 k4 k5 k6 u hu
  have hu0 : 0 < u := k4.trans_le hu.1
  have hpv := psi_pos hn k5
  refine ⟨?_, ?_, ?_⟩
  · simpa using h1 k1 (k1.trans hu.1) hu.1
  · have h8 : v ^ (p + 1) * e.psi f v ≤ u ^ (p + 1) * e.psi f u := h2 k2 (k2.trans hu.1) hu.1
    have h9 : (v / (v + step)) ^ (p + 1) ≤ (v / u) ^ (p + 1) := by
      refine Real.rpow_le_rpow (by have := step_pos; positivity) ?_ (by linarith)
      exact div_le_div_of_nonneg_left k4.le hu0 hu.2
    refine (mul_le_mul_of_nonneg_right (k6.trans h9) hpv.le).trans ?_
    rw [Real.div_rpow k4.le hu0.le, div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hu0 _)]
    linarith
  · have h8 := h7 u (k3.trans hu.1)
    rw [dist_zero_right, Real.norm_eq_abs] at h8
    convert h8 using 2
    rw [drop, ← ord]
    field_simp
    linear_combination (1 - ord f e u) * e.sq_rho

/-- A function on the cells that is close to `A v` has the integral `step * A v`. -/
theorem tendsto_cell {A : ℝ → ℝ} (hc : ContinuousOn g (Ioi a)) (hA : ∀ v > a, 0 < A v)
    (h : ∀ ε > 0, ∀ᶠ v in atTop, ∀ u ∈ Icc v (v + step), |g u - A v| ≤ ε * A v) :
    Tendsto (fun v => (∫ u in v..v + step, g u) / A v) atTop (𝓝 step) := by
  have h0 := step_pos
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  filter_upwards [h (δ / (2 * step)) (by positivity), eventually_gt_atTop a] with v h1 hv
  have hAv := hA v hv
  have hle : v ≤ v + step := by linarith
  have h2 : IntervalIntegrable g volume v (v + step) := by
    refine (hc.mono fun u hu => ?_).intervalIntegrable
    rw [uIcc_of_le hle] at hu; exact hv.trans_le hu.1
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := v + step)
    (f := fun u => g u - A v) (C := δ / (2 * step) * A v) fun u hu => by
      rw [uIoc_of_le hle] at hu; exact h1 u ⟨hu.1.le, hu.2⟩
  rw [intervalIntegral.integral_sub h2 intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, add_sub_cancel_left, abs_of_pos h0, Real.norm_eq_abs] at h3
  rw [Real.dist_eq, div_sub' hAv.ne', abs_div, abs_of_pos hAv, div_lt_iff₀ hAv, mul_comm (A v)]
  refine h3.trans_lt ?_
  have : δ / (2 * step) * A v * step = δ / 2 * A v := by field_simp
  rw [this]
  nlinarith

end CritShape

open CritShape

theorem cell_size : CellSize := by
  intro f hf hl e p h hL
  have hi := hf.density.integrable
  obtain ⟨-, a, ha, hn, hs⟩ := id h
  have hle : ∀ v, v ≤ v + step := fun v => by linarith [step_pos]
  simp only [integral_strip e _ (hle _)]
  constructor
  · refine tendsto_cell (a := a) (continuousOn_psi hn.smooth.continuousOn)
      (fun v hv => psi_pos hn hv) fun ε hε => ?_
    filter_upwards [cell_near hi h hL hε] with v h1 u hu
    obtain ⟨h2, h3, -⟩ := h1 u hu
    rw [abs_le]; constructor <;> nlinarith
  · refine tendsto_cell (a := a) (continuousOn_psi (continuousOn_rate hn))
      (fun v hv => Real.rpow_pos_of_pos (psi_pos hn hv) _) fun ε hε => ?_
    set η := min (ε / 2) (1 / 2)
    have hη : 0 < η := by positivity
    have hη1 : η ≤ 1 / 2 := min_le_right _ _
    have hη2 : η ≤ ε / 2 := min_le_left _ _
    filter_upwards [cell_near hi h hL hη, eventually_gt_atTop a] with v h1 hv u hu
    obtain ⟨h2, h3, h4⟩ := h1 u hu
    have hpv := psi_pos hn hv
    have hpu := psi_pos hn (hv.trans_le hu.1)
    rw [abs_le] at h4
    rw [psi_rate hn (hv.trans_le hu.1)]
    set A := e.psi f v ^ (2 / 3 : ℝ)
    have hA : 0 < A := Real.rpow_pos_of_pos hpv _
    have k1 : e.psi f u ^ (2 / 3 : ℝ) ≤ A :=
      Real.rpow_le_rpow hpu.le h2 (by norm_num)
    have k2 : (1 - η) * A ≤ e.psi f u ^ (2 / 3 : ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow (by nlinarith) h3 (by norm_num))
      rw [Real.mul_rpow (by linarith) hpv.le]
      refine mul_le_mul_of_nonneg_right ?_ hA.le
      exact Real.self_le_rpow_of_le_one (by linarith) (by linarith) (by norm_num)
    have k3 : ord f e u ^ (1 / 3 : ℝ) ≤ 1 + η := by
      refine (Real.rpow_le_rpow (by linarith) (by linarith : ord f e u ≤ 1 + η)
        (by norm_num)).trans ?_
      exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    have k4 : 1 - η ≤ ord f e u ^ (1 / 3 : ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow (by linarith) (by linarith : 1 - η ≤ ord f e u)
        (by norm_num))
      exact Real.self_le_rpow_of_le_one (by linarith) (by linarith) (by norm_num)
    have k5 := mul_le_mul k1 k3 (by linarith) hA.le
    have k6 := mul_le_mul k2 k4 (by linarith) (by positivity)
    rw [abs_le]; constructor <;> nlinarith

/-! ### Flat cells -/

namespace CritShape

/-- Two distances in a cell differ by a factor of at most `√2`. -/
theorem exp_ratio (e : End) {u' : ℝ} (hu : u ∈ Icc v (v + step)) (hu' : u' ∈ Icc v (v + step)) :
    Real.exp (-(e.ρ * u)) ≤ √2 * Real.exp (-(e.ρ * u')) := by
  rw [← exp_step, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rcases e.rho with h | h <;> rw [h] <;> linarith [hu.1, hu.2, hu'.1, hu'.2]

/-- A far cell lies in a slightly longer interval of the arm. -/
theorem cell_arm (hav : a < v) :
    Icc (cellLeft e v) (cellLeft e v + cellLen e v) ⊆ e.arm a := by
  rw [cell_eq]
  exact image_mono fun u hu => hav.trans_le hu.1

theorem cell_win (hf : Density f) (hn : Nice f (e.arm a)) (hav : a < v) :
    Win f (cellLeft e v) (cellLen e v)
      (∫ x in cellLeft e v..cellLeft e v + cellLen e v, f x) := by
  have hw := cellLen_pos e v
  have hsub := cell_arm (e := e) hav
  have hle : cellLeft e v ≤ cellLeft e v + cellLen e v := by linarith
  refine ⟨hw, ?_, fun x _ => hf.nonneg x, ?_, ?_, rfl⟩
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on hf.integrable.intervalIntegrable
      (fun x hx => hn.pos x (hsub (Ioo_subset_Icc_self hx))) (by linarith)
  · refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rw [uIcc_of_le hle]; exact hn.smooth.mono hsub
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact ((hn.continuousOn_deriv (e.isOpen_arm a)).mono hsub).pow 2

theorem sqrt_two_lt : √2 < 1.42 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem lt_sqrt_two : 1.41 < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

end CritShape

theorem cell_flat : CellFlat := by
  intro f hf hl e p h hL
  obtain ⟨-, a, ha, hn, hs⟩ := id h
  filter_upwards [cell_near hf.density.integrable h hL (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_gt_atTop a] with v h1 hv
  have hsub := cell_arm (e := e) hv
  refine ⟨cell_win hf.density hn hv, ?_, fun x hx y hy => ?_⟩
  · exact (hn.monotone (e.isOpen_arm a) (e.ordConnected_arm a)).imp
      (fun h => h.mono hsub) fun h => h.mono hsub
  · rw [cell_eq] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨u', hu', rfl⟩ := hy
    rw [e.f_pt f u, e.f_pt f u']
    have hpv := psi_pos hn hv
    have h2 := (h1 u hu).1
    have h3 := (h1 u' hu').2.1
    have h4 : e.psi f u ≤ 4 / 3 * e.psi f u' := by linarith
    have h5 := mul_le_mul (exp_ratio e hu hu') h4 (psi_nonneg hf.density e u) (by positivity)
    refine h5.trans ?_
    have h6 : 0 ≤ Real.exp (-(e.ρ * u')) * e.psi f u' :=
      mul_nonneg (Real.exp_pos _).le (psi_nonneg hf.density e u')
    nlinarith [sqrt_two_lt]

/-! ### The shape of a cell -/

namespace CritShape

/-- The relative change of the distance over a cell, from left to right. -/
def shift (e : End) : ℝ := if e.σ = 1 then √2 - 1 else 1 / √2 - 1

theorem shift_mem (e : End) : -(1 / 3) < shift e ∧ shift e < 1 / 2 ∧ shift e ≠ 0 := by
  have h1 := sqrt_two_lt
  have h2 := lt_sqrt_two
  have h0 : (0 : ℝ) < √2 := by positivity
  rw [shift]
  split_ifs
  · exact ⟨by linarith, by linarith, by linarith⟩
  · have h3 : 1 / √2 = √2 / 2 := by
      rw [div_eq_div_iff h0.ne' two_ne_zero, Real.mul_self_sqrt two_pos.le]; ring
    rw [h3]
    exact ⟨by linarith, by linarith, by linarith⟩

theorem log_shift (e : End) : Real.log (1 + shift e) = e.σ * step := by
  rw [shift, step]
  rcases e.dir with h | h
  · rw [ite_eq_left h, h, add_sub_cancel, Real.log_sqrt two_pos.le, one_mul]
  · rw [ite_eq_right (by rw [h]; norm_num), h, add_sub_cancel, one_div, Real.log_inv,
      Real.log_sqrt two_pos.le]
    ring

/-- The distance is an affine function on a cell. -/
theorem cell_dist (e : End) (v : ℝ) : ∃ T, 0 < T ∧ e.σ * (cellLeft e v - e.z) = T ∧
    e.σ * cellLen e v = shift e * T := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : 1 < √2 := by linarith [lt_sqrt_two]
  have hinv : 1 / √2 < 1 := (div_lt_one h2).2 h3
  have key : ∀ x y : ℝ, 0 < x → 0 < y → e.pt v = e.z + e.σ * x → e.pt (v + step) = e.z + e.σ * y →
      (e.σ = 1 → max x y = min x y * √2) → (e.σ = -1 → min x y = max x y * (1 / √2)) →
      ∃ T, 0 < T ∧ e.σ * (cellLeft e v - e.z) = T ∧ e.σ * cellLen e v = shift e * T := by
    intro x y hx hy h4 h5 h6 h7
    rw [cellLeft, cellLen, h4, h5, shift]
    rcases e.dir with h | h
    · refine ⟨min x y, lt_min hx hy, ?_, ?_⟩
      · rw [h, one_mul, one_mul, one_mul, min_add_add_left]; ring
      · have h8 : |y - x| = max x y - min x y := by rw [max_sub_min_eq_abs', abs_sub_comm]
        rw [ite_eq_left h, h, one_mul, one_mul, one_mul, add_sub_add_left_eq_sub, h8, h6 h]; ring
    · refine ⟨max x y, lt_max_of_lt_left hx, ?_, ?_⟩
      · rw [h, min_add_add_left, neg_one_mul, neg_one_mul, neg_one_mul, min_neg_neg]; ring
      · have h8 : |x - y| = max x y - min x y := by rw [max_sub_min_eq_abs']
        rw [ite_eq_right (by rw [h]; norm_num), h, add_sub_add_left_eq_sub,
          show -1 * y - -1 * x = x - y by ring, h8, h7 h]; ring
  have hx := Real.exp_pos (e.ρ * v)
  have h9 : Real.exp (e.ρ * (v + step)) = Real.exp (e.ρ * v) * Real.exp (e.ρ * step) := by
    rw [← Real.exp_add]; ring_nf
  refine key (Real.exp (e.ρ * v)) (Real.exp (e.ρ * (v + step))) hx (Real.exp_pos _) rfl rfl ?_ ?_
  all_goals
    intro _
    rw [h9]
    rcases e.rho with h | h
  · rw [h, one_mul, one_mul, exp_step] at *
    have := le_mul_of_one_le_right (Real.exp_pos v).le h3.le
    rw [max_eq_right this, min_eq_left this]
  · rw [h, neg_one_mul step, Real.exp_neg step, exp_step, ← one_div]
    rw [h] at hx
    have := mul_le_of_le_one_right hx.le hinv.le
    rw [max_eq_left this, min_eq_right this]
    field_simp
  · rw [h, one_mul step, exp_step]
    rw [h] at hx
    have := le_mul_of_one_le_right hx.le h3.le
    rw [max_eq_right this, min_eq_left this]
    field_simp
  · rw [h, neg_one_mul step, Real.exp_neg step, exp_step, ← one_div]
    rw [h] at hx
    have := mul_le_of_le_one_right hx.le hinv.le
    rw [max_eq_left this, min_eq_right this]

end CritShape

end TameBins.Profile.Tails
