module

public import TameBins.CriticalShape
import Mathlib.Tactic

/-!
# The limit shape of a cell

`cell_shape`: a far cell, scaled to `[0,1]`, is close in `C¹` to `c / log (1+c) / (1 + c s)`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open OracleCount OracleCount.LineCount TameBins.Sparse.Ends
open TameBins.Exhaust (Nice)

namespace CritShape

variable {f : ℝ → ℝ} {e : End} {a q s v ε : ℝ}

theorem shift_pos (e : End) (hs : s ∈ Icc (0 : ℝ) 1) : 1 / 2 < 1 + shift e * s := by
  obtain ⟨h1, h2, -⟩ := shift_mem e
  nlinarith [hs.1, hs.2]

theorem limit_eq (e : End) (s : ℝ) : cellLimit e s = e.σ * shift e * (1 / step) / (1 + shift e * s) := by
  change shift e / Real.log (1 + shift e) / (1 + shift e * s) = _
  have h := step_pos.ne'
  have h1 := e.dir_ne
  rw [log_shift]
  congr 1
  field_simp
  linear_combination (-shift e) * e.sq_dir

theorem limit_deriv (e : End) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (cellLimit e) (-(e.σ * shift e ^ 2 * (1 / step)) / (1 + shift e * s) ^ 2) s := by
  have h0 : 1 + shift e * s ≠ 0 := by linarith [shift_pos e hs]
  have h1 : HasDerivAt (fun s => 1 + shift e * s) (shift e) s := by
    simpa using ((hasDerivAt_id s).const_mul (shift e)).const_add 1
  have h2 := (hasDerivAt_const s (e.σ * shift e * (1 / step))).div h1 h0
  refine (h2.congr_of_eventuallyEq (.of_forall fun s => limit_eq e s)).congr_deriv ?_
  congr 1; ring

/-- The scaled cell and its slope in terms of `ψ` and the order. -/
theorem scaled (hn : Nice f (e.arm a)) (hs' : Falls f e a) (hav : a < v) (hq : 0 < q)
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ u ∈ Icc v (v + step),
      unitFun f (cellLeft e v) (cellLen e v) q s =
        e.σ * shift e * (e.psi f u / q) / (1 + shift e * s) ∧
      deriv (unitFun f (cellLeft e v) (cellLen e v) q) s =
        -(e.σ * shift e ^ 2 * (ord f e u * e.psi f u / q)) / (1 + shift e * s) ^ 2 := by
  have hw := cellLen_pos e v
  have hx : cellLeft e v + cellLen e v * s ∈ Icc (cellLeft e v) (cellLeft e v + cellLen e v) := by
    constructor <;> nlinarith [hs.1, hs.2]
  rw [cell_eq] at hx
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨T, hT, h1, h2⟩ := cell_dist e v
  have h3 : Real.exp (e.ρ * u) = T * (1 + shift e * s) := by
    rw [← e.mul_pt, hux]
    linear_combination h1 + s * h2
  have h4 : cellLen e v = e.σ * shift e * T := by
    linear_combination e.σ * h2 - cellLen e v * e.sq_dir
  have h5 : 0 < 1 + shift e * s := by linarith [shift_pos e hs]
  refine ⟨u, hu, ?_, ?_⟩
  · rw [unitFun, ← hux, e.f_pt f u, Real.exp_neg, h3, h4]
    field_simp
  · rw [deriv_unitFun, ← hux, deriv_pt hn hs' (hav.trans_le hu.1), h3, h4]
    field_simp
    linear_combination (-(e.σ * shift e ^ 2 * ord f e u * e.psi f u)) * e.sq_dir

theorem scaled_smooth (hn : Nice f (e.arm a)) (hav : a < v) (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ 1 (unitFun f (cellLeft e v) (cellLen e v) q) s := by
  have hw := cellLen_pos e v
  have hx : cellLeft e v + cellLen e v * s ∈ e.arm a :=
    cell_arm hav (by constructor <;> nlinarith [hs.1, hs.2])
  have h1 : ContDiffAt ℝ 1 (fun s => cellLeft e v + cellLen e v * s) s := by fun_prop
  exact contDiffAt_const.mul ((hn.contDiffAt (e.isOpen_arm a) hx).comp s h1)

/-- The distance of two such quotients. -/
theorem quot_near {A B b c t m : ℝ} (hc : |c| ≤ 1) (ht : 0 < m) (hm : m ≤ t) (h : |A - B| ≤ b) :
    |c * A / t - c * B / t| ≤ b / m := by
  have ht0 : 0 < t := ht.trans_le hm
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos ht0]
  have h1 : |c| * |A - B| ≤ b := (mul_le_of_le_one_left (abs_nonneg _) hc).trans h
  exact div_le_div₀ ((abs_nonneg _).trans h) h1 ht hm

end CritShape

open CritShape

theorem cell_shape : CellShape := by
  intro f hf hl e p h hL σ hσ
  have hi := hf.density.integrable
  have h0 := step_pos
  obtain ⟨-, a, ha, hn, hs⟩ := id h
  set ε := min (1 / 2) (σ * step / 16)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε ≤ σ * step / 16 := min_le_right _ _
  obtain ⟨v₀, hv₀⟩ := eventually_atTop.1 ((cell_near hi h hL hε).and (eventually_gt_atTop a))
  refine ⟨v₀, fun v hv => ?_⟩
  obtain ⟨h1, hav⟩ := hv₀ v hv
  have hW := cell_win (e := e) hf.density hn hav
  set q := ∫ x in cellLeft e v..cellLeft e v + cellLen e v, f x with hq
  have hq0 : 0 < q := hW.hq
  have hpv := psi_pos hn hav
  -- the mass of the cell
  have hle : v ≤ v + step := by linarith
  have hint : IntervalIntegrable (e.psi f) volume v (v + step) := by
    refine ((continuousOn_psi hn.smooth.continuousOn).mono fun u hu => ?_).intervalIntegrable
    rw [uIcc_of_le hle] at hu; exact hav.trans_le hu.1
  have hq1 : q ≤ step * e.psi f v := by
    rw [hq, integral_cell]
    have := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
      fun u hu => (h1 u hu).1
    simpa using this
  have hq2 : step * ((1 - ε) * e.psi f v) ≤ q := by
    rw [hq, integral_cell]
    have := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
      fun u hu => (h1 u hu).2.1
    rwa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
  -- the two quotients are close to `1 / step`
  have k1 : ∀ u ∈ Icc v (v + step), |e.psi f u / q - 1 / step| ≤ 2 * ε / step := by
    intro u hu
    obtain ⟨h2, h3, -⟩ := h1 u hu
    rw [div_sub_div _ _ hq0.ne' h0.ne', abs_div, abs_of_pos (mul_pos hq0 h0),
      div_le_div_iff₀ (mul_pos hq0 h0) h0]
    have h4 : |e.psi f u * step - q * 1| ≤ step * (ε * e.psi f v) := by
      rw [abs_le]; constructor <;> nlinarith
    have h5 : step * (ε * e.psi f v) ≤ 2 * ε * q := by
      have : step * e.psi f v ≤ 2 * q := by nlinarith [mul_pos h0 hpv]
      nlinarith
    nlinarith
  have k2 : ∀ u ∈ Icc v (v + step), |ord f e u * e.psi f u / q - 1 / step| ≤ 4 * ε / step := by
    intro u hu
    obtain ⟨h2, h3, h4⟩ := h1 u hu
    have h5 := k1 u hu
    have h6 : 0 ≤ e.psi f u / q := div_nonneg (psi_nonneg hf.density e u) hq0.le
    have h7 : e.psi f u / q ≤ 2 / step := by
      have h8 := (abs_le.1 h5).2
      have h9 : 2 * ε / step ≤ 1 / step := by gcongr; linarith
      have : 2 / step = 1 / step + 1 / step := by ring
      linarith
    have h8 : ord f e u * e.psi f u / q - 1 / step =
        (ord f e u - 1) * (e.psi f u / q) + (e.psi f u / q - 1 / step) := by ring
    rw [h8]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h6]
    have h9 := mul_le_mul h4 h7 h6 hε.le
    have : 4 * ε / step = ε * (2 / step) + 2 * ε / step := by ring
    linarith
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (unitFun f (cellLeft e v) (cellLen e v) q) s :=
    fun s hs => (scaled_smooth hn hav hs).differentiableAt one_ne_zero
  have hU : ∀ s ∈ Icc (0 : ℝ) 1, UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s :=
    uniqueDiffOn_Icc zero_lt_one
  obtain ⟨c1, c2, c3⟩ := shift_mem e
  have hc : |shift e| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨q, hq0, rfl, ⟨hW.h1, fun s hs => (scaled_smooth hn hav hs).contDiffWithinAt,
    fun s hs' => ?_, fun s hs' => ?_⟩, fun s hs' => ⟨?_, ?_⟩⟩
  · refine mul_pos (div_pos (cellLen_pos e v) hq0) (hn.pos _ (cell_arm hav ?_))
    have := cellLen_pos e v
    constructor <;> nlinarith [hs'.1, hs'.2]
  · rw [(hd s hs').derivWithin (hU s hs'), deriv_unitFun]
    have := cellLen_pos e v
    refine mul_ne_zero (by positivity) (hn.slope _ (cell_arm hav ?_))
    constructor <;> nlinarith [hs'.1, hs'.2]
  · obtain ⟨u, hu, h2, -⟩ := scaled hn hs hav hq0 hs'
    rw [h2, limit_eq]
    refine (quot_near (m := 1 / 2) (by rwa [abs_mul, e.abs_dir, one_mul]) (by norm_num)
      (shift_pos e hs').le (k1 u hu)).trans ?_
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨u, hu, -, h2⟩ := scaled hn hs hav hq0 hs'
    rw [(hd s hs').derivWithin (hU s hs'), h2, (limit_deriv e hs').hasDerivWithinAt.derivWithin
      (hU s hs'), ← neg_mul (e.σ * shift e ^ 2) (1 / step),
      ← neg_mul (e.σ * shift e ^ 2) (ord f e u * e.psi f u / q)]
    refine (quot_near (m := 1 / 4) ?_ (by norm_num) ?_ (k2 u hu)).trans ?_
    · rw [abs_neg, abs_mul, e.abs_dir, one_mul, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hc
    · nlinarith [shift_pos e hs']
    · rw [div_div, div_le_iff₀ (by positivity)]
      nlinarith

end TameBins.Profile.Tails
