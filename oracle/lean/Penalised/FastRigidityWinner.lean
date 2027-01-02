module
public import Penalised.FastRigidityClass
import Mathlib.Tactic

/-! One exceptional set for all amplitudes, length and height restrictions, block counts, and phase classes on every segment. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityWinner
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian PressureSlope RefreshNormal RigidityTheorem RigidityRates RigidityHeight RigidityLabels RigidityClass
open scoped Classical

variable {m : ℕ} {G : Grid m} {p : ℝ}

/-- The anchor can be any selected cut in the segment, in particular its first cut. -/
structure Qualified (G : Grid m) (z : Vec m) (p : ℝ) : Prop where
  positive : 0 < band p
  widths : narrow (select G z)
  heights : close (select G z) (fitted (path G z))
  count : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ m*G.step → y-x ≤ 2*(RigidityScale.length p:ℝ) →
    |y-x-(insideBins (select G z) x y).card| ≤ 4 + 7000000*log p
  cut : ∀ x y : ℝ, 0 ≤ x → y ≤ m*G.step → y-x = RigidityRates.span p →
    ∃ u ∈ Ioo x y, IsKnot (select G z) u
  phase : ∀ x y : ℝ, 0 ≤ x → y ≤ m*G.step → y-x ≤ RigidityRates.span p →
    ∀ u ∈ Icc x y, IsKnot (select G z) u →
      Fits (select G z) x y (band p) (label (index u (band p) positive))
  best : ∀ x y w : ℝ, Fits (select G z) x y (band p) w →
    ∃ h : (menu G x y (band p) w).Nonempty,
      value h (path G z) = PressureGrid.gain G z (select G z)

theorem eventual :
    ∀ᶠ p : ℝ in atTop, ∀ {m : ℕ} {G : Grid m}, Experiment G p →
      ∃ E : Set (Vec m), MeasurableSet E ∧ (joint (Fin m)).real E ≤ p^(-226:ℝ) ∧
      ∀ z ∉ E, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)), Qualified G (t • z) p := by
  filter_upwards [length_rate,phase_rate (by norm_num : (0:ℝ) < 1/2),
    RigidityRates.long.eventually (eventually_gt_atTop (2:ℝ)),eventually_ge_atTop (125:ℝ)]
    with p hk hφ hl hp m G h
  have hp' : 2 ≤ p := by linarith
  have hj := segments_ge (by linarith : 1 ≤ p)
  have hb : 0 < band p := by unfold band; positivity
  refine ⟨_,RigidityUniform.meas G (RigidityScale.threshold p),
    RigidityUniform.rare G h.unit hp' h.dimension (sqrt_nonneg _)
      (RigidityScale.threshold_sq hp').ge,?_⟩
  intro z hz t ht
  have hr := rigidity hp h hz ht
  have P := RigidityScale.params hp ht h.unit h.fine h.horizon h.dimension hz
  have hn := RigidityHeight.widths hr hk
  have hc := RigidityHeight.heights P hk hr.valid
  refine ⟨hb,hn,hc,?_,?_,?_,fun _ _ _ hs => agrees h.full _ hn hc hs⟩
  · intro x y hx hxy hy hs
    have h' := RigidityTrim.count hr hx hxy hy hs
    rw [RigidityScale.threshold_sq hp'] at h'
    linarith only [h']
  · intro x y hx hy hs
    exact RigidityPhase.exists_cut hr.valid hx hy (by linarith)
  intro x y hx hy hs u hu hu'
  have hj' : 0 < (segments p:ℝ) := by linarith
  exact assigned hr hx hy hj ((le_div_iff₀ hj').mp hs) hu hu' hb (by
    rw [show band p / 2 = 1/2*band p by ring]
    exact hφ)

end OracleCount.Penalised.Extreme.Fast.RigidityWinner
