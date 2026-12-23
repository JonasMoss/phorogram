module

public import GeneralPilot.Project
public import GeneralPilot.Slopes
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The projected pilot

Any pilot that satisfies (R) is projected onto continuous linear splines on about n^{1/3} equal
intervals. The projection satisfies (R) again. Its slopes satisfy (D) since it is a spline.

The analysis of splines supplies the nodal interpolation error o(J⁻²) and the slope bound for
splines that satisfy (R). `projected_pilot` is stated for the grid ⌈n^{1/3}⌉ and
`projected_pilot_range` for every grid between n^{1/3}/2 and 2 n^{1/3}. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

variable {f : ℝ → ℝ} {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {J : ℕ → ℕ}

/-- The number of spline intervals at sample size n. -/
def grid (n : ℕ) : ℕ := max 1 ⌈(n:ℝ)^(1/3:ℝ)⌉₊

theorem grid_pos (n : ℕ) : 0 < grid n := lt_of_lt_of_le one_pos (le_max_left _ _)

theorem le_grid (n : ℕ) : (n:ℝ)^(1/3:ℝ) ≤ grid n :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)

theorem grid_le {n : ℕ} (hn : 1 ≤ n) : (grid n : ℝ) ≤ 2 * (n:ℝ)^(1/3:ℝ) := by
  have h1 : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h2 := (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le
  rw [grid, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

theorem grid_range : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^(1/3:ℝ)/2 ≤ grid n ∧ (grid n:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  exact ⟨by linarith [le_grid n], grid_le hn⟩

/-- A grid of order n^{1/3} tends to infinity. -/
theorem range_tendsto (hJ : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/2 ≤ J n) : Tendsto J atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)/2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num)
  exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _ hJ h)

/-- Projection preserves (R), for every grid of order at least n^{1/3}. -/
theorem projected_risk (h : H1Density f) (hq : PilotRisk f q) (hJ0 : ∀ n, 0 < J n)
    (hJ : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/2 ≤ J n) :
    PilotRisk f fun n X => hatProj (J n) (q n X) where
  l2 n := (hq.l2 n).hatProj _
  int := by
    filter_upwards [hq.int] with n hn
    exact hatProj_sqDist_integrable h (hJ0 n) (hq.l2 n) hn
  lim := by
    have hu := hq.lim.add (((nodal_error h.ac h.sq).comp (range_tendsto hJ)).const_mul 4)
    rw [mul_zero, add_zero] at hu
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hu
    · exact mul_nonneg (by positivity) (integral_nonneg fun X => sqDist_nonneg _ _)
    · filter_upwards [hq.int, hJ] with n hn hJn
      have h1 := hatProj_risk_le h (hJ0 n) (hq.l2 n) hn fun i => f (i / J n)
      have e : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
      have h2 : (n:ℝ)^(2/3:ℝ) ≤ 4 * (J n:ℝ)^2 := by
        have h0 : 0 ≤ (n:ℝ)^(1/3:ℝ) := by positivity
        rw [e]; nlinarith
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
      have h4 := mul_le_mul_of_nonneg_right h2 (sqDist_nonneg (nodal (J n) f) f)
      simp only [Function.comp_apply]
      rw [mul_add] at h3
      refine h3.trans (add_le_add_right (h4.trans_eq (by ring)) _)

/-- The projection onto any grid of order n^{1/3} satisfies (R) and (D). -/
theorem projected_pilot_range (h : H1Density f) (hq : PilotRisk f q) (hJ0 : ∀ n, 0 < J n)
    (hJ : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1/3:ℝ)/2 ≤ J n ∧ (J n:ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ)) :
    PilotRisk f (fun n X => hatProj (J n) (q n X)) ∧
      SlopeClose f (fun n X => hatProj (J n) (q n X)) := by
  have hR := projected_risk h hq hJ0 (hJ.mono fun _ hn => hn.1)
  refine ⟨hR, ?_⟩
  have e : (fun n X => hatProj (J n) (q n X)) =
      fun n X => hatSum (J n) (hatCoef (J n) (q n X)) :=
    funext fun n => (hq.l2 n).hatProj_eq (J n)
  rw [e] at hR ⊢
  exact slopeClose_of_spline h hJ (fun n i => (hq.l2 n).measurable_hatCoef (J n) i) hR

/-- **The projected pilot.** Every pilot that satisfies (R) becomes one that satisfies (R) and
(D) after projection onto linear splines on ⌈n^{1/3}⌉ equal intervals. -/
theorem projected_pilot (h : H1Density f) (hq : PilotRisk f q) :
    PilotRisk f (fun n X => hatProj (grid n) (q n X)) ∧
      SlopeClose f (fun n X => hatProj (grid n) (q n X)) :=
  projected_pilot_range h hq grid_pos grid_range

end OracleCount.GeneralPilot
