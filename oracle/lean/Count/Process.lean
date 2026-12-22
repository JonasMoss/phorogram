module

public import Count.Chain
public import Count.LocalWindow

/-! Starting assumptions on the Poisson process and the common event for
all rounded approximations. All independence is within a single resolution. -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε y C : ℝ} {τ : Ω → Finset ℝ} {g : Rules}

structure MeshLaws (P : Measure Ω) (ε : ℝ) (τ : Ω → Finset ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1
  measurable : ∀ n k, k < n → Measurable (cellData τ n k)
  law : ∀ n k, k < n → P.map (cellData τ n k) = poissonMeasure (cellRate ε n k)
  independent : ∀ n, iIndepFun (fun k : Fin n => cellData τ n k.val) P
  times : ∀ᵐ w ∂P, ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1

theorem measurable_preState (ε : ℝ) (s : Finset ℝ) : Measurable (preState ε s) := by
  have hm (u : ℝ) : Measurable (fun t : ℝ => if u < t then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
  exact (measurable_const.mul (Finset.measurable_sum s (fun i _ => hm i))).sub
    (measurable_id.div_const ε)

theorem preState_zero {s : Finset ℝ} (ht : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) :
    preState ε s 0 = 0 := by
  rw [preState, Finset.sum_eq_zero (fun t h => ite_eq_right (ht t h).1.not_gt)]
  simp

theorem MeshLaws.interior (h : MeshLaws P ε τ) :
    ∀ᵐ w ∂P, ∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1 := by
  filter_upwards [h.times, cellData_no_fixed_jump h.measurable h.law h.times 1] with w hw hn
  intro t ht
  exact ⟨(hw t ht).1.le, (hw t ht).2.lt_of_ne (fun he => hn (he ▸ ht))⟩

/-- Work on one measurable event. Null exceptions from the path convention
are discarded once, independently of any rule or curve picked on the event. -/
theorem MeshLaws.good (h : MeshLaws P ε τ) (hy : 1 ≤ y) (hC : 1 ≤ C)
    (ht : ListedTail P (fun w => preState ε (τ w)) τ g C ε y) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-y) ∧ ∀ w ∈ G,
      (∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1) ∧ SelectionEvent (preState ε (τ w)) (τ w) g C ε y := by
  have hw := preState_windowTail h.positive h.measurable h.law h.independent h.times
  obtain ⟨G,hm,hp,hs⟩ := selection_event hy hC hw ht
  let bad := {w | ¬ ∀ t ∈ τ w, t ∈ Ico (0:ℝ) 1}
  have hn : P bad = 0 := ae_iff.mp h.interior
  refine ⟨G ∩ (toMeasurable P bad)ᶜ, hm.inter (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_inter, compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    simpa [measureReal_def, measure_toMeasurable, hn] using hp
  · intro w hmem
    exact ⟨Classical.byContradiction fun hb => hmem.2 (subset_toMeasurable P bad hb), hs w hmem.1⟩

theorem MeshLaws.simultaneous (h : MeshLaws P ε τ) (hy : 1 ≤ y) (hC : 1 ≤ C)
    (ht : ListedTail P (fun w => preState ε (τ w)) τ g C ε y) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-y) ∧
      ∀ w ∈ G, DyadicEstimates (preState ε (τ w)) (τ w) g C ε y := by
  obtain ⟨G,hm,hp,hs⟩ := h.good hy hC ht
  refine ⟨G,hm,hp,fun w hw => ?_⟩
  obtain ⟨hτ,hg⟩ := hs w hw
  exact hg.estimates hC hy h.small hτ (preState_zero hτ) (measurable_preState _ _)

theorem MeshLaws.continuous_tail (h : MeshLaws P ε τ) (hg : ∀ j, Continuous (g j)) :
    ListedTail P (fun w => preState ε (τ w)) τ g C ε y := by
  have hp (j) : Continuous (previous g j) := by
    cases j with
    | zero => exact continuous_const
    | succ j => exact hg j
  exact fun j _ c => listed_bernstein h.positive h.measurable h.law h.independent h.times
    (hg j) (hp j) c

/-- Smooth half-secant tests used in the joint tube estimate. -/
theorem MeshLaws.smooth_event (h : MeshLaws P ε τ) (hy : 1 ≤ y) :
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ 12 * exp (-y) ∧
      ∀ w ∈ G, DyadicEstimates (preState ε (τ w)) (τ w) (smoothRules ε) 5 ε y :=
  h.simultaneous hy (by norm_num)
    (h.continuous_tail (fun j => Tube.continuous_test _ _))

end OracleCount
