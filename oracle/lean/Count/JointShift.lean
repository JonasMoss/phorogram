module

public import Count.JointTube
public import Count.Shift

/-! The same event controls the joint tube mass and the final shifted sign
test. The tube failure parameter may be fixed before the shift is chosen. -/

open MeasureTheory Real Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

theorem timePeak_le_of_tubeMass {s : Finset ℝ} {Q ε : ℝ} {J : ℕ}
    (hQ : 1 ≤ Q) (hJ : ε ≤ width J)
    (h : ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1, tubeMass ε s u a ≤ Q * a) :
    timePeak (preState ε s) J ≤ Q := by
  apply csSup_le (show (timeRatios (preState ε s) J).Nonempty from ⟨1, Or.inl rfl⟩)
  rintro r (hr | ⟨u,j,hu,hj,rfl⟩)
  · exact hr.trans_le hQ
  have ha : width j ∈ Icc ε 1 :=
    ⟨hJ.trans (width_anti.antitone hj),
      (width_anti.antitone (Nat.zero_le j)).trans_eq (by simp [width])⟩
  exact (div_le_iff₀ (width_pos j)).mpr ((time_le_tubeMass _ _ _ _).trans (h u hu _ ha))

universe v
variable {C x y δ : ℝ}

/-- A cutoff independent of the jump size, with no remaining hypothesis
on the unmeasured pathwise time supremum. -/
theorem joint_shift_event (l : ℕ) (hC : 1 ≤ C) (hx : 1 ≤ x) (hy : 1 ≤ y) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P],
      ∀ (J : ℕ) (b ε : ℝ) (τ : Ω → Finset ℝ),
      m < J+l → ε ≤ width J → ε ≤ C * width (J+l) → |b| ≤ C * width (J+l) →
      MeshLaws P ε τ →
      ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-x) + 12 * exp (-y) ∧
        ∀ w ∈ G,
          (∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
            tubeMass ε (τ w) u a ≤ tubeFactor * x^12 * a) ∧
          ∀ u, HasEnergyOn u 0 1 1 → (∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ width m) →
          ∀ v, Rounded u (J+l) v →
          |realization ε (τ w) (fun t => if b < preState ε (τ w) t - v t then 1 else 0) -
           realization ε (τ w) (fun t => if 0 < preState ε (τ w) t then 1 else 0)| < δ := by
  have hB : 1 ≤ tubeFactor * x^12 :=
    one_le_mul_of_one_le_of_one_le tubeFactor_ge (one_le_pow₀ hx)
  obtain ⟨m,hm⟩ := shift_cutoff l hC hy hB hδ
  refine ⟨m, ?_⟩
  intro Ω _ P _ J b ε τ hj hJ he hb h
  obtain ⟨G,hg,hp,hs⟩ := h.tube_event hx
  obtain ⟨F,hf,hq,ht⟩ := h.sign_event hy hC (J+l) b
  refine ⟨G ∩ F,hg.inter hf,?_,fun w hw =>
    ⟨hs w hw.1, hm J b ε (τ w) _ hj he hb (ht w hw.2)
      (timePeak_le_of_tubeMass hB hJ (hs w hw.1))⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (add_le_add hp hq)

end OracleCount
