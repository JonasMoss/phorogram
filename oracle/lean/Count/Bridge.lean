module

public import Count.Process

/-! Connect the simultaneous estimates to the tube bootstrap. The remaining
geometric input identifies finite moves with a physical path. None of the
hypotheses below require a tail bound, or measurable choice of a curve. -/

open MeasureTheory Set Real OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

variable {ι : Type*} {ε y : ℝ} {τ : Finset ℝ}

/-- A certificate for one terminal decomposition. For every coarser level
the family includes a path paying at least its time mass. Only curves
meeting the tube need certificates. -/
structure Presentation (τ : Finset ℝ) (P : ι → Tube.Path ε) (i : ι) where
  u : ℝ → ℝ
  v : ℕ → ℝ → ℝ
  level : ℕ
  energy : HasEnergyOn u 0 1 1
  rounded : ∀ j ≤ level, Rounded u j (v j)
  radius : (P i).a = width level
  hit : ∃ t ∈ Icc (0:ℝ) 1, |preState ε τ t - u t| ≤ 2
  start : (P i).X 0 = preState ε τ 0 - v level 0
  finish : (P i).X (P i).n = preState ε τ 1 - v level 1
  variation : (∑ k ∈ Finset.range (P i).n, Tube.variation ((P i).m k)) ≤ 2
  integral : chainValue ε τ (smoothRules ε) v (preState ε τ) level = (P i).integral
  cover : ∀ j ≤ level, ∃ i' : ι,
    volume.real (timeTubeSet (preState ε τ) u (width j)) ≤ (P i').ratio * width j

def tubeConstant := 16 + incrementConstant 5 (roundingCost 0)

theorem tubeConstant_ge : 1 ≤ tubeConstant := by
  unfold tubeConstant incrementConstant cellConstant roundingCost
  norm_num

theorem SelectionEvent.chainControl {P : ι → Tube.Path ε} {H : ℝ}
    (h : SelectionEvent (preState ε τ) τ (smoothRules ε) 5 ε y)
    (he : 0 < ε) (he' : ε ≤ 1) (hy : 1 ≤ y) (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1)
    (p : ∀ i, Presentation τ P i) (hH : 0 ≤ H) (ht : ∀ i, (P i).total ≤ H) :
    Tube.chainControl P tubeConstant y := by
  obtain ⟨hQ,_,hp⟩ := Tube.peak_bounds P he hH ht
  have hz : preState ε τ 0 = 0 := preState_zero hτ
  have hb : ∀ t ∈ Icc (0:ℝ) 1, |preState ε τ t| ≤ 8*y :=
    fun _ ht => h.windows.global hy he' hz ht
  let M (i : ι) := chainValue ε τ (smoothRules ε) (p i).v (preState ε τ)
  have step (i : ι) : |M i 0| ≤ incrementConstant 5 (roundingCost 0) * y^2 ∧
      ∀ j < (p i).level, |M i (j+1) - M i j| ≤
        incrementConstant 5 (roundingCost 0) * y^2 * Tube.peak P ^ (5/6:ℝ) *
          (1 + ((j+1:ℕ):ℝ))^3 * ((1/2:ℝ)^(1/6:ℝ))^(j+1) := by
    have hJ : ε ≤ width (p i).level := (P i).scale.trans_eq (p i).radius
    have h5 : ε ≤ 5 * width (p i).level := by linarith
    have hc := h.chain (J := (p i).level) (l := 0) (by norm_num) hy he' hτ hz
      (measurable_preState _ _) h5 (smooth_admissible he hJ)
      (p i).energy (p i).rounded hQ (fun j hj => by
        obtain ⟨i', hi⟩ := (p i).cover j hj
        exact hi.trans (mul_le_mul_of_nonneg_right (hp i') (width_pos j).le))
    exact And.intro (hc.1 (p i).hit) hc.2
  refine ⟨H, M,
    fun i => (p i).level, hH, ht, fun i => (p i).integral, ?_, ?_⟩
  · intro i
    have hv := (p i).rounded _ le_rfl
    have hv' := approx_endpoint (p i).energy (v := (p i).v (p i).level) (fun t h =>
      (hv.approx t h).trans ((width_anti.antitone (Nat.zero_le _)).trans_eq (by simp [width])))
    have hcost := (P i).cost_le hy (p i).start (p i).finish hz
      (hb 1 ⟨zero_le_one, le_rfl⟩) (p i).variation hv'
    unfold tubeConstant
    nlinarith only [hcost, (step i).1, hy]
  · intro i j hj
    refine ((step i).2 j hj).trans ?_
    have hq := zero_le_one.trans hQ
    have hk : incrementConstant 5 (roundingCost 0) ≤ tubeConstant :=
      le_add_of_nonneg_left (by norm_num)
    gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Finset ℝ}

/-- The fourth moment is uniform in the jump size and family. The path
decomposition and coverage need only hold almost surely. -/
theorem MeshLaws.envelope (h : MeshLaws μ ε T) {I : Ω → Type*}
    (P : ∀ w, I w → Tube.Path ε)
    (hrep : ∀ᵐ w ∂μ, (∃ H : ℝ, 0 ≤ H ∧ ∀ i, (P w i).total ≤ H) ∧
      ∀ i, Nonempty (Presentation (T w) (P w) i)) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ w, 1 ≤ Q w) ∧
      Integrable (fun w => Q w ^ 4) μ ∧
      (∫ w, Q w ^ 4 ∂μ) ≤ Tube.momentBound 12 ((2 * (Tube.chainFactor*tubeConstant))^6) 4 ∧
      ∀ᵐ w ∂μ, ∀ i, (P w i).ratio ≤ Q w := by
  classical
  let fail := {w | ¬ ((∃ H : ℝ, 0 ≤ H ∧ ∀ i, (P w i).total ≤ H) ∧
    ∀ i, Nonempty (Presentation (T w) (P w) i))}
  have hfail : μ fail = 0 := ae_iff.mp hrep
  have hy (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  choose G hm hp hs using fun n : ℕ => h.good (hy n) (by norm_num : (1:ℝ) ≤ 5)
    (h.continuous_tail (g := smoothRules ε) (fun _ => Tube.continuous_test _ _))
  let bad (n : ℕ) := (G n)ᶜ ∪ toMeasurable μ fail
  have hm' (n : ℕ) : MeasurableSet (bad n) :=
    (hm n).compl.union (measurableSet_toMeasurable _ _)
  have hp' (n : ℕ) : μ.real (bad n) ≤ 12 * exp (-((n:ℝ)+1)) := by
    refine (measureReal_union_le _ _).trans ?_
    simpa [measureReal_def, measure_toMeasurable, hfail] using hp n
  apply Tube.exists_tube_envelope bad P h.positive tubeConstant_ge (by norm_num) hm' hp'
  intro n w hw
  obtain ⟨hw₁,hw₂⟩ := not_or.mp hw
  obtain ⟨ht,hg⟩ := hs n w (not_not.mp hw₁)
  obtain ⟨⟨H,hH,hp⟩,hpres⟩ := not_not.mp (show ¬ w ∈ fail from
    fun hbad => hw₂ (subset_toMeasurable _ _ hbad))
  exact hg.chainControl h.positive h.small (hy n) ht (fun i => Classical.choice (hpres i)) hH hp

end OracleCount
