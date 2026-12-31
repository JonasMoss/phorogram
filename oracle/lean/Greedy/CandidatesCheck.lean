import Greedy.Candidates

/-! # An example and the axiom audit for Proposition D of
oracle/notes/random-candidates-samples.md -/

open MeasureTheory Set Filter GreedyCandidates OracleCount.GeneralPilot
open scoped Topology ENNReal

/-- One full wave on each outer quarter, and 1 between. -/
noncomputable def wave (x : ℝ) : ℝ :=
  if x ≤ 1/4 then 1 + Real.sin (8*Real.pi*x) else if x ≤ 3/4 then 1 else 1 + Real.sin (8*Real.pi*x)

theorem wave_continuous : Continuous wave := by
  unfold wave
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) ?_) (by fun_prop) (by fun_prop) ?_
  · rintro x rfl
    rw [show 8*Real.pi*(3/4) = (6:ℕ)*Real.pi by push_cast; ring, Real.sin_nat_mul_pi, add_zero]
  · rintro x rfl
    rw [ite_eq_left (by norm_num), show 8*Real.pi*(1/4) = 2*Real.pi by ring, Real.sin_two_pi, add_zero]

theorem wave_integral (u v : ℝ) : ∫ x in u..v, (1 + Real.sin (8*Real.pi*x)) =
    (v-u) - (Real.cos (8*Real.pi*v) - Real.cos (8*Real.pi*u))/(8*Real.pi) := by
  have hp := Real.pi_pos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x - Real.cos (8*Real.pi*x)/(8*Real.pi)) (fun x _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · ring
  · have h := (hasDerivAt_id x).sub ((((hasDerivAt_id x).const_mul (8*Real.pi)).cos).div_const (8*Real.pi))
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring

/-- The hypotheses hold for a concrete density. -/
theorem wave_flatMiddle : FlatMiddle wave where
  cont := wave_continuous.continuousOn
  nonneg x _ := by
    have := Real.neg_one_le_sin (8*Real.pi*x)
    unfold wave; split_ifs <;> linarith
  left := by
    rw [intervalIntegral.integral_congr (g := fun x => 1 + Real.sin (8*Real.pi*x)) fun x hx => ?_,
      wave_integral, show 8*Real.pi*(1/4) = 2*Real.pi by ring]
    · simp
    · rw [uIcc_of_le (by norm_num)] at hx
      simp only [wave]
      rw [ite_eq_left hx.2]
  middle x hx := by
    unfold wave
    split_ifs with h1
    · rw [le_antisymm h1 hx.1, show 8*Real.pi*(1/4) = 2*Real.pi by ring, Real.sin_two_pi, add_zero]
    · rfl
    · exact absurd hx.2 ‹_›
  right := by
    rw [intervalIntegral.integral_congr (g := fun x => 1 + Real.sin (8*Real.pi*x)) fun x hx => ?_,
      wave_integral, show 8*Real.pi*(3/4) = (3:ℕ)*(2*Real.pi) by push_cast; ring,
      show 8*Real.pi*1 = (4:ℕ)*(2*Real.pi) by push_cast; ring, Real.cos_nat_mul_two_pi,
      Real.cos_nat_mul_two_pi]
    · norm_num
    · rw [uIcc_of_le (by norm_num)] at hx
      simp only [wave]
      rw [ite_eq_right (by linarith [hx.1])]
      split_ifs with h
      · rw [le_antisymm h hx.1, show 8*Real.pi*(3/4) = (6:ℕ)*Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi]; simp
      · rfl
  uneven := ⟨1/16, by constructor <;> norm_num, by
    unfold wave
    rw [ite_eq_left (by norm_num), show 8*Real.pi*(1/16) = Real.pi/2 by ring, Real.sin_pi_div_two]
    norm_num⟩

/-- Two candidates per bin already fail for this density. -/
example : Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
    ∫⁻ p, ENNReal.ofReal (finalLoss wave p.1 p.2) ∂(sampleLaw wave n).prod (candLaw 2)) atTop (𝓝 ∞) :=
  (flat_middle_sticks wave_flatMiddle 2).2

#check @flat_middle_sticks
#print axioms flat_middle_sticks
#print axioms finalLoss_tendsto
#print axioms wave_flatMiddle
