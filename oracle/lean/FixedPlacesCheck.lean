import FixedPlaces.Main
import EdgePlaces.Short
import Mathlib.Tactic

/-! Audit of equal bins and of Kogure's bins against the best partitions fixed before the data. Run
with `lake env lean oracle/lean/FixedPlacesCheck.lean`. The examples use the densities 1/2 + x and
3x². -/

open MeasureTheory Set Filter
open OracleCount OracleCount.FixedPlaces OracleCount.GridGeneral OracleCount.GeneralPilot
open OracleCount.FewKnots
open scoped Topology
noncomputable section

#print axioms placed_limit
#print axioms best_number
#print axioms equal_limit
#print axioms equal_count
#print axioms equal_ge
#print axioms equal_best_iff
#print axioms kogure_attains
#print axioms only_kogure
#print axioms kogure_placement

theorem ramp_deriv (y : ℝ) : deriv density y = 1 := by
  have : HasDerivAt density 1 y := by
    unfold density; simpa using (hasDerivAt_id y).const_add (1/2:ℝ)
  exact this.deriv

/-- For 1/2 + x the best equal bins have the limit r_*. -/
example : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * equalRisk density n) atTop
    (𝓝 (3/(2*(6:ℝ)^(1/3:ℝ)))) := by
  have h := equal_limit density_h1
  simpa [ramp_deriv] using h

/-- For 1/2 + x the mean loss of ⌊n^(1/3)⌋ equal bins is 13/12 n^(-2/3) to first order. -/
example : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, histLoss density X (FrequencyRule.evenBins ⌊(n:ℝ)^(1/3:ℝ)⌋₊) ∂sampleLaw density n) atTop
    (𝓝 (13/12)) := by
  have hK : Tendsto (fun n : ℕ => (⌊(n:ℝ)^(1/3:ℝ)⌋₊:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have h := equal_count density_h1 one_pos hK
  norm_num [ramp_deriv] at h ⊢
  exact h

/-- For 1/2 + x equal bins are not as good as the best fixed bins. -/
example : ∫ y in (0:ℝ)..1, (density y * |deriv density y|)^(2/3:ℝ) <
    (∫ y in (0:ℝ)..1, (deriv density y)^2)^(1/3:ℝ) := by
  refine lt_of_le_of_ne (equal_ge density_h1) fun h => ?_
  obtain ⟨a, ha⟩ := (equal_best_iff density_h1).1 h.symm
  have h1 : ∀ᵐ y ∂volume.restrict (Ioc (0:ℝ) 1), y ∈ ({1/a - 1/2} : Set ℝ) := by
    filter_upwards [ha] with y hy
    rw [ramp_deriv] at hy
    have h0 : a ≠ 0 := by rintro rfl; norm_num at hy
    unfold density at hy
    rw [mem_singleton_iff, eq_sub_iff_add_eq, eq_div_iff h0]; linarith
  have h2 := measure_mono_null (μ := volume.restrict (Ioc (0:ℝ) 1)) (s := univ)
    (t := {y | y ∉ ({1/a - 1/2} : Set ℝ)} ∪ {1/a - 1/2}) (fun y _ => by
      by_cases h : y ∈ ({1/a - 1/2} : Set ℝ)
      · exact Or.inr h
      · exact Or.inl h) (measure_union_null h1 (by simp))
  simp at h2

/-- For 1/2 + x Kogure's bins exist and attain the best limit. -/
example : ∃ x > 0, ∃ c > 0, ∃ r, Placement r c ∧ ∃ p : ℕ → ℕ → ℝ,
    (∀ K, 0 < K → PlacedBy r (p K) K) ∧ ∀ K : ℕ → ℕ,
      Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 x) →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, histLoss density X (binsOf (p (K n)) (K n)) ∂sampleLaw density n) atTop
        (𝓝 (3/(2*(6:ℝ)^(1/3:ℝ)) * ∫ y in (0:ℝ)..1, (density y * |deriv density y|)^(2/3:ℝ))) := by
  have hm : ∀ᵐ y ∂unitVol, y ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  obtain ⟨x, hx, c, hc, r, hr, hk⟩ := kogure_placement (f := density) (c := (1/9)^(1/3:ℝ))
    (by positivity) (hm.mono fun y hy => by unfold density; linarith [hy.1]) (by
      simp only [ramp_deriv]
      refine ContinuousOn.intervalIntegrable fun y hy => ContinuousAt.continuousWithinAt ?_
      rw [uIcc_of_le zero_le_one] at hy
      have h1 : 0 < 6 * density y := by unfold density; linarith [hy.1]
      have h2 : Continuous density := by unfold density; fun_prop
      exact ContinuousAt.rpow_const (continuousAt_const.div (continuous_const.mul h2).continuousAt
        h1.ne') (Or.inr (by norm_num))) (hm.mono fun y hy => by
      rw [ramp_deriv]
      refine Real.rpow_le_rpow (by norm_num) ?_ (by norm_num)
      unfold density
      rw [div_le_div_iff₀ (by norm_num) (by linarith [hy.1])]; linarith [hy.2])
  obtain ⟨p, hp⟩ := exists_points hc hr
  exact ⟨x, hx, c, hc, r, hr, p, fun K hK => (hp K hK).1, fun K hK =>
    kogure_attains density_h1 hc hr hx hk (fun K hK => (hp K hK).1) hK⟩

/-- The density 3x². -/
def square (x : ℝ) : ℝ := 3*x^2

theorem square_deriv (y : ℝ) : deriv square y = 6*y := by
  have : HasDerivAt square (6*y) y := by
    unfold square; exact ((hasDerivAt_pow 2 y).const_mul 3).congr_deriv (by push_cast; ring)
  exact this.deriv

theorem square_h1 : H1Density square := by
  refine ⟨?_, ?_, fun x _ => by unfold square; positivity, ?_⟩
  · have hl : LipschitzOnWith 6 square (uIcc 0 1) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [uIcc_of_le zero_le_one] at hx hy
      rw [Real.dist_eq, Real.dist_eq, show square x - square y = 3*(x+y)*(x-y) by unfold square; ring,
        abs_mul, abs_of_nonneg (by linarith [hx.1, hy.1])]
      have : 3*(x+y) ≤ 6 := by linarith [hx.2, hy.2]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    exact hl.absolutelyContinuousOnInterval
  · simp only [square_deriv]; exact Continuous.intervalIntegrable (by fun_prop) _ _
  · simp only [square]; rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num

/-- For 3x² the best equal bins are as good as any bins fixed before the data. -/
example : (∫ y in (0:ℝ)..1, (deriv square y)^2)^(1/3:ℝ) =
    ∫ y in (0:ℝ)..1, (square y * |deriv square y|)^(2/3:ℝ) :=
  (equal_best_iff square_h1).2 ⟨12, ae_of_all _ fun y => by rw [square_deriv, square]; ring⟩
