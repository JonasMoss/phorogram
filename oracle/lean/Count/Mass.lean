module

public import Count.Bridge

/-! The physical tube is closed in the state variable. Its time component
uses (0,1] and the jump contribution evaluates the state strictly before
each jump. Both use the same target curve and radius. -/

open MeasureTheory Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

def tubeMass (ε : ℝ) (τ : Finset ℝ) (u : ℝ → ℝ) (a : ℝ) : ℝ :=
  volume.real (timeTubeSet (preState ε τ) u a) +
    ∑ t ∈ τ, if |preState ε τ t - u t| ≤ a then ε^2 else 0

variable {u : ℝ → ℝ} {ε a b : ℝ} {τ : Finset ℝ}

theorem time_le_tubeMass (ε : ℝ) (τ : Finset ℝ) (u : ℝ → ℝ) (a : ℝ) :
    volume.real (timeTubeSet (preState ε τ) u a) ≤ tubeMass ε τ u a := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem tubeMass_mono (h : a ≤ b) : tubeMass ε τ u a ≤ tubeMass ε τ u b := by
  apply add_le_add (timeTubeSet_mono h)
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs <;> first | exact le_rfl | positivity | linarith

theorem tubeMass_eq_zero (ht : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) (ha : a ≤ 2)
    (hn : ¬ ∃ t ∈ Icc (0:ℝ) 1, |preState ε τ t - u t| ≤ 2) :
    tubeMass ε τ u a = 0 := by
  have h (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) : ¬ |preState ε τ t - u t| ≤ a :=
    fun h' => hn ⟨t,ht',h'.trans ha⟩
  have hs : timeTubeSet (preState ε τ) u a = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun t hx => h t (Ioc_subset_Icc_self hx.1) hx.2
  rw [tubeMass, hs, measureReal_empty, zero_add]
  exact Finset.sum_eq_zero fun t ht' => ite_eq_right (h t (Ico_subset_Icc_self (ht t ht')))

/-- Measurability on the unit interval is enough, since a curve is
unconstrained off the window. -/
theorem tubeTime_integral (hu : HasEnergyOn u 0 1 1) (ε a : ℝ) (τ : Finset ℝ) :
    IntervalIntegrable
      (fun t => if |preState ε τ t - u t| ≤ a then (1:ℝ) else 0) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, if |preState ε τ t - u t| ≤ a then (1:ℝ) else 0) =
      volume.real (timeTubeSet (preState ε τ) u a) := by
  let v := fun x : ℝ => u (max 0 (min x 1))
  have hv : Measurable v := (hu.continuousOn.comp_continuous
    (show Continuous (fun x : ℝ => max 0 (min x 1)) by fun_prop)
    (fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)).measurable
  let s := {t | |preState ε τ t - v t| ≤ a}
  have hs : MeasurableSet s :=
    measurableSet_le (continuous_abs.measurable.comp ((measurable_preState ε τ).sub hv)) measurable_const
  have he : Ioc (0:ℝ) 1 ∩ s = timeTubeSet (preState ε τ) u a := by
    ext t
    by_cases h : t ∈ Ioc (0:ℝ) 1
    · simp [timeTubeSet, s, v, h, min_eq_left h.2, max_eq_right h.1.le]
    · simp [timeTubeSet, h]
  have heq : EqOn (fun t => if |preState ε τ t - u t| ≤ a then (1:ℝ) else 0)
      (s.indicator (fun _ => 1)) (Ioc 0 1) := by
    intro t ht
    simp [indicator, s, v, min_eq_left ht.2, max_eq_right ht.1.le]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_congr_fun heq measurableSet_Ioc, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_indicator hs, setIntegral_const]
  exact ⟨(integrableOn_const (by finiteness)).indicator hs, by simp [he]⟩

/-- Upper dyadic rounding at an arbitrary positive radius costs a factor
of two. The rounded scale is never smaller than the jump size. -/
theorem covering_radius (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ j : ℕ, a ≤ width j ∧ width j ≤ 2*a := by
  have h : ∃ j : ℕ, width j < a :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually_lt_const ha).exists
  have hpos : 0 < Nat.find h := by
    by_contra! hn
    have := Nat.find_spec h
    rw [Nat.eq_zero_of_le_zero hn, width, pow_zero] at this
    exact ha'.not_gt this
  have hle := le_of_not_gt (Nat.find_min h (Nat.sub_lt hpos Nat.one_pos))
  refine ⟨Nat.find h - 1, hle, ?_⟩
  rw [width_succ, Nat.sub_add_cancel hpos]
  exact mul_le_mul_of_nonneg_left (Nat.find_spec h).le (by norm_num)

end OracleCount
