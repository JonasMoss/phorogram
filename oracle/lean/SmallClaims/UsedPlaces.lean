import GridH1.FullCount
import GridGeneral.Count
import H1Counts.Public
import Mathlib.Tactic

/-! # The share of places that are used on a coarse grid

`GridGeneral.psi u` is the chance that a place of the lattice model with parameter u is an edge of
the best partition. For a grid with r places per natural length u = r⁻³. For the density (x+a)² the
quotient f'²/f is the constant 4, so `grid_critical_count` contains psi at one point only. The
order of the same count is known for all grids at once (`grid_count_full`), which gives the order of
psi. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace OracleCount.SmallClaims
open GeneralPilot SharpRisk GridGeneral GridH1 GridMiddle

/-- The shift for which (x+a)² has mass one on [0,1]. -/
def shift : ℝ := (√(11/3) - 1)/2

theorem shift_mem : 0 < shift ∧ shift < 1/2 := by
  have h1 : 1 < √(11/3) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √(11/3) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold shift; constructor <;> linarith

theorem shift_eq : shift^2 + shift + 1/3 = 1 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 11/3 by norm_num)
  unfold shift; nlinarith

/-- The density (x+a)². -/
def square (x : ℝ) : ℝ := (x + shift)^2

theorem square_deriv (x : ℝ) : HasDerivAt square (2*(x+shift)) x := by
  have h : HasDerivAt (fun y : ℝ => (y + shift)^2) _ x :=
    ((hasDerivAt_id' x).add_const shift).fun_pow 2
  exact h.congr_deriv (by norm_num)

theorem square_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < square x := by
  have := shift_mem.1
  have := hx.1
  unfold square; positivity

theorem square_h1 : H1Density square := by
  have hd : deriv square = fun x => 2*(x+shift) := funext fun x => (square_deriv x).deriv
  refine ⟨?_, ?_, fun x hx => (square_pos hx).le, ?_⟩
  · have hc : ContDiff ℝ 1 square := by unfold square; fun_prop
    obtain ⟨K, hK⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_uIcc (0:ℝ) 1)
      isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  · rw [hd]; exact Continuous.intervalIntegrable (by fun_prop) _ _
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (x+shift)^3/3)
      (fun x _ => ?_) (Continuous.intervalIntegrable (by unfold square; fun_prop) _ _)]
    · linear_combination shift_eq
    · exact ((((hasDerivAt_id' x).add_const shift).pow 3).div_const 3).congr_deriv
        (by unfold square; norm_num)

theorem square_nonuniform : ∃ x ∈ Icc (0:ℝ) 1, square x ≠ 1 := by
  refine ⟨0, by simp, ?_⟩
  unfold square
  nlinarith [shift_mem.1, shift_mem.2]

/-- The limit in `grid_critical_count` for (x+a)² is psi at the one point 4/l³. -/
theorem square_share {l : ℝ} (hl : 0 < l) :
    ∫ x in (0:ℝ)..1, {x | deriv square x ≠ 0}.indicator
      (fun x => psi (deriv square x ^ 2 / (l^3 * square x))) x = psi (4/l^3) := by
  rw [intervalIntegral.integral_congr (g := fun _ => psi (4/l^3)) fun x hx => ?_]
  · simp
  rw [uIcc_of_le zero_le_one] at hx
  have h := square_pos hx
  have h0 : x + shift ≠ 0 := by unfold square at h; exact fun h' => by simp [h'] at h
  have hd : deriv square x = 2*(x+shift) := (square_deriv x).deriv
  beta_reduce
  rw [indicator_of_mem (show x ∈ {x | deriv square x ≠ 0} by simpa [hd] using h0), hd]
  congr 1
  unfold square
  field_simp
  norm_num

/-- Both orders at one grid: l psi(4/l³) is of order min(l, l^{1/5}). -/
theorem share_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ l : ℝ, 0 < l →
    c*min l (l^(1/5:ℝ)) ≤ l*psi (4/l^3) ∧ l*psi (4/l^3) ≤ C*min l (l^(1/5:ℝ)) := by
  have h := square_h1
  have := h.prob
  obtain ⟨c, C, hc, hC, H⟩ := grid_count_full h (fun x hx => square_pos hx) square_nonuniform
  refine ⟨c, C, hc, hC, fun l hl => ?_⟩
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  let G := fun n : ℕ => ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊
  have hG : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 l) :=
    (tendsto_nat_floor_mul_div_atTop hl.le).comp hT
  have hz : volume {x ∈ Icc (0:ℝ) 1 | square x = 0} = 0 := by
    rw [show {x ∈ Icc (0:ℝ) 1 | square x = 0} = ∅ from
      eq_empty_of_forall_notMem fun x hx => (square_pos hx.1).ne' hx.2, measure_empty]
  have h1 := (grid_critical_count h hz hl hG).1
  rw [square_share hl] at h1
  have h2 : Tendsto (fun n : ℕ => (∫ X, gridMinOf square (G n) X ∂sampleLaw square n)/(n:ℝ)^(1/3:ℝ))
      atTop (𝓝 (l*psi (4/l^3))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1)
    have hi := (counts_integrable h.dens n (G n)).1
    rw [(ext_counts square n (G n)).1, h.law_ext] at hi
    have e : (∫ X, gridMinOf square (G n) X ∂sampleLaw square n)/(n:ℝ)^(1/3:ℝ) - l*psi (4/l^3) =
        ∫ X, (gridMinOf square (G n) X/(n:ℝ)^(1/3:ℝ) - l*psi (4/l^3)) ∂sampleLaw square n := by
      rw [integral_sub (hi.div_const _) (integrable_const _), integral_div]; simp
    rw [e]
    exact norm_integral_le_integral_norm _
  have h3 : Tendsto (fun n : ℕ => min ((G n:ℝ)/(n:ℝ)^(1/3:ℝ)) (((G n:ℝ)/(n:ℝ)^(1/3:ℝ))^(1/5:ℝ)))
      atTop (𝓝 (min l (l^(1/5:ℝ)))) := hG.min (hG.rpow_const (Or.inl hl.ne'))
  have h4 : ∀ᶠ n : ℕ in atTop, 0 < G n ∧ countScale n (G n)/(n:ℝ)^(1/3:ℝ) =
      min ((G n:ℝ)/(n:ℝ)^(1/3:ℝ)) (((G n:ℝ)/(n:ℝ)^(1/3:ℝ))^(1/5:ℝ)) := by
    filter_upwards [eventually_gt_atTop 0, hT.eventually_ge_atTop (1/l),
      hT.eventually_ge_atTop (l+1), hG.eventually_lt_const (lt_add_one l)] with n hn g1 g2 g3
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have t0 : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
    have hG0 : 0 < G n := Nat.floor_pos.2 (by rw [div_le_iff₀ hl] at g1; linarith)
    have e1 : gridOrder n (G n) = (n:ℝ)^(1/3:ℝ) * ((G n:ℝ)/(n:ℝ)^(1/3:ℝ))^(1/5:ℝ) := by
      rw [gridOrder, Real.div_rpow (by positivity) t0.le, ← Real.rpow_mul hn0.le, ← mul_div_assoc,
        mul_div_right_comm, ← Real.rpow_sub hn0]
      norm_num
    have e2 : (n:ℝ)^(2/3:ℝ) = (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have e3 : ((G n:ℝ)/(n:ℝ)^(1/3:ℝ))^(1/5:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) g3.le (by norm_num)).trans (le_trans ?_ g2)
      exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    refine ⟨hG0, ?_⟩
    rw [countScale, e1, e2, min_eq_left (mul_le_mul_of_nonneg_left e3 t0.le),
      ← min_div_div_right t0.le, mul_div_cancel_left₀ _ t0.ne']
  constructor
  · refine le_of_tendsto_of_tendsto (h3.const_mul c) h2 ?_
    filter_upwards [h4, H] with n ⟨g0, g1⟩ g2
    rw [← g1, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (g2 (G n) g0).1 (by positivity)
  · refine le_of_tendsto_of_tendsto h2 (h3.const_mul C) ?_
    filter_upwards [h4, H] with n ⟨g0, g1⟩ g2
    rw [← g1, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (g2 (G n) g0).2 (by positivity)

/-- **The share of used places.** psi(u) is of order u^{4/15} for 0 < u ≤ 1. -/
theorem psi_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
    c*u^(4/15:ℝ) ≤ psi u ∧ psi u ≤ C*u^(4/15:ℝ) := by
  obtain ⟨c, C, hc, hC, H⟩ := share_order
  refine ⟨c*(4:ℝ)^(-(4/15):ℝ), C*(4:ℝ)^(-(4/15):ℝ), by positivity, by positivity, fun u hu hu1 => ?_⟩
  set l := (4/u)^(1/3:ℝ) with hle
  have h4 : 1 ≤ 4/u := by rw [le_div_iff₀ hu]; linarith
  have hl1 : 1 ≤ l := Real.one_le_rpow h4 (by norm_num)
  have hl : 0 < l := by linarith
  have e1 : l^3 = 4/u := by
    rw [hle, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have e2 : 4/l^3 = u := by rw [e1]; field_simp
  have e3 : min l (l^(1/5:ℝ)) = l*((4:ℝ)^(-(4/15):ℝ)*u^(4/15:ℝ)) := by
    rw [min_eq_right (Real.rpow_le_self_of_one_le hl1 (by norm_num))]
    have e4 : (4:ℝ)^(-(4/15):ℝ)*u^(4/15:ℝ) = l^(-(4/5):ℝ) := by
      rw [hle, ← Real.rpow_mul (by positivity), Real.div_rpow (by norm_num) hu.le,
        show (1/3:ℝ)*(-(4/5)) = -(4/15) by norm_num, Real.rpow_neg hu.le, div_inv_eq_mul]
    rw [e4]
    nth_rw 2 [← Real.rpow_one l]
    rw [← Real.rpow_add hl]; norm_num
  have h := H l hl
  rw [e2, e3] at h
  exact ⟨le_of_mul_le_mul_left (by linarith [h.1]) hl, le_of_mul_le_mul_left (by linarith [h.2]) hl⟩

end OracleCount.SmallClaims
