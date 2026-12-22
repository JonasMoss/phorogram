module

public import Count.Absolute
public import Count.Family

/-! Joint Poisson tube lemma. The event and envelope depend only on the
configuration, with the quantifiers over curves and radii inside a single
almost-sure assertion. The moment bound depends only on the order. -/

open MeasureTheory Set Real OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε y : ℝ} {τ : Ω → Finset ℝ}

/-- The physical quantity in the tube lemma, written as an integral and
the actual number of jumps that land in the pre-jump tube. -/
theorem tubeMass_formula {u : ℝ → ℝ} (hu : HasEnergyOn u 0 1 1)
    (ε : ℝ) (s : Finset ℝ) (a : ℝ) :
    tubeMass ε s u a =
      (∫ t in (0:ℝ)..1, if |preState ε s t - u t| ≤ a then (1:ℝ) else 0) +
      ε^2 * ((s.filter fun t => |preState ε s t - u t| ≤ a).card : ℝ) := by
  rw [tubeMass, (tubeTime_integral hu ε a s).2, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_comm (ε^2)]

/-- Exponential failure probability for a polynomial bound that holds
simultaneously on an uncountable family of physical tubes. -/
theorem MeshLaws.tube_event (h : MeshLaws P ε τ) (hy : 1 ≤ y) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-y) ∧
      ∀ w ∈ G, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        tubeMass ε (τ w) u a ≤ tubeFactor * y^12 * a := by
  obtain ⟨G,hm,hp,hs⟩ := h.good hy (by norm_num : (1:ℝ) ≤ 5)
    (h.continuous_tail (g := smoothRules ε) (fun _ => Tube.continuous_test _ _))
  refine ⟨G,hm,hp,fun w hw => ?_⟩
  obtain ⟨ht,he⟩ := hs w hw
  exact he.tube_mass h.positive h.small hy ht

/-- One measurable envelope has every fixed integer moment uniformly
bounded for all jump sizes in (0,1]. No path presentation is assumed. -/
theorem MeshLaws.tube_envelope (h : MeshLaws P ε τ) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ w, 1 ≤ Q w) ∧
      (∀ k : ℕ, Integrable (fun w => Q w ^ k) P ∧
        (∫ w, Q w ^ k ∂P) ≤ Tube.momentBound 12 tubeFactor k) ∧
      ∀ᵐ w ∂P, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        tubeMass ε (τ w) u a ≤ Q w * a := by
  have hy (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  choose G hm hp hs using fun n => h.tube_event (hy n)
  let bad (n : ℕ) := (G n)ᶜ
  have hm' (n) : MeasurableSet (bad n) := (hm n).compl
  refine ⟨Tube.envelope bad tubeFactor, Tube.envelope_measurable bad hm' _,
    Tube.envelope_ge_one bad tubeFactor_ge,
    Tube.envelope_moment bad (by norm_num) (zero_le_one.trans tubeFactor_ge) hm' hp, ?_⟩
  filter_upwards [Tube.firstGood_success bad hp] with w hw
  exact hs (Tube.firstGood bad w) w (not_not.mp hw)

/-- The fourth-moment statement for the absolutely continuous curves of
the paper. Square integrability is explicit because the Bochner integral
of a nonintegrable function is defined to be zero in Lean. -/
theorem MeshLaws.fourth_moment_envelope (h : MeshLaws P ε τ) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ w, 1 ≤ Q w) ∧
      Integrable (fun w => Q w ^ 4) P ∧
      (∫ w, Q w ^ 4 ∂P) ≤ Tube.momentBound 12 tubeFactor 4 ∧
      ∀ᵐ w ∂P, ∀ u : ℝ → ℝ, AbsolutelyContinuousOnInterval u 0 1 →
        IntervalIntegrable (fun t => deriv u t ^ 2) volume 0 1 →
        (∫ t in (0:ℝ)..1, deriv u t ^ 2) ≤ 1 →
        ∀ a ∈ Icc ε 1,
          (∫ t in (0:ℝ)..1, if |preState ε (τ w) t - u t| ≤ a then (1:ℝ) else 0) +
          ε^2 * (((τ w).filter fun t => |preState ε (τ w) t - u t| ≤ a).card : ℝ)
          ≤ Q w * a := by
  obtain ⟨Q,hQ,h1,hk,hs⟩ := h.tube_envelope
  refine ⟨Q,hQ,h1,(hk 4).1,(hk 4).2,?_⟩
  filter_upwards [hs] with w hw
  intro u hu hi he a ha
  have hE := HasEnergyOn.of_absolute zero_le_one hu hi he
  rw [← tubeMass_formula hE]
  exact hw u hE a ha

end OracleCount
