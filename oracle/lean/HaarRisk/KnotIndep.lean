module

public import HaarRisk.KnotFreeTents
public import HaarRisk.KnotIndepTests
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Tactic

/-! # Independence of successful blocks and of small-gain tests

See oracle/notes/knot-stein.md, "Counting the successful changes".
At the start of the last block the future increment process is independent
of all earlier observations. Success events and the missing-improvement
tests each form an independent family. We do not require independence
between the two tests within a block. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

variable {Ω : Type*} {n : ℕ} {δ A : ℝ} {W : ℝ≥0 → Ω → ℝ}

private def future (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (ω : Ω) (t : ℝ≥0) := W (a+t) ω - W a ω

private def past (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (ω : Ω) (t : Iic a) := W t.val ω

private def LocalTest (W : ℝ≥0 → Ω → ℝ) (a δ : ℝ) (E : Set Ω) : Prop :=
  ∀ m : MeasurableSpace Ω,
    (∀ t ∈ Icc a (a+26*δ), Measurable[m] (fun ω => W t.toNNReal ω - W a.toNNReal ω)) →
      MeasurableSet[m] E

private theorem LocalTest.future_meas {E : Set Ω} {a : ℝ} (h : LocalTest W a δ E) :
    MeasurableSet[MeasurableSpace.comap (future W a.toNNReal) inferInstance] E := by
  let m := MeasurableSpace.comap (future W a.toNNReal) inferInstance
  have hm : Measurable[m] (future W a.toNNReal) := Measurable.of_comap_le le_rfl
  apply h
  intro t ht
  let u := t.toNNReal - a.toNNReal
  have he : (fun ω => W t.toNNReal ω - W a.toNNReal ω) = fun ω => future W a.toNNReal ω u := by
    simp [future, u, add_tsub_cancel_of_le (Real.toNNReal_mono ht.1)]
  rw [he]
  exact (measurable_pi_apply _).comp hm

private theorem LocalTest.past_meas {E : Set Ω} {a b : ℝ} (h : LocalTest W a δ E)
    (hab : a + 26*δ ≤ b) :
    MeasurableSet[MeasurableSpace.comap (past W b.toNNReal) inferInstance] E := by
  let m := MeasurableSpace.comap (past W b.toNNReal) inferInstance
  have hm : Measurable[m] (past W b.toNNReal) := Measurable.of_comap_le le_rfl
  apply h
  intro t ht
  let u : Iic b.toNNReal := ⟨t.toNNReal, Real.toNNReal_mono (ht.2.trans hab)⟩
  let v : Iic b.toNNReal := ⟨a.toNNReal, Real.toNNReal_mono (ht.1.trans (ht.2.trans hab))⟩
  let _ : MeasurableSpace Ω := m
  exact ((measurable_pi_apply u).comp hm).sub ((measurable_pi_apply v).comp hm)

private theorem path_cont (hc : ∀ ω, Continuous (fun t => W t ω)) (ω : Ω) :
    Continuous (path W ω) := by
  exact ((hc ω).comp (show Continuous Real.toNNReal by fun_prop)).add (by fun_prop)

private theorem path_inc {a : ℝ} [MeasurableSpace Ω]
    (hm : ∀ t ∈ Icc a (a+26*δ), Measurable (fun ω => W t.toNNReal ω - W a.toNNReal ω))
    (t : ℝ) (ht : t ∈ Icc a (a+26*δ)) :
    Measurable (fun ω => path W ω t - path W ω a) := by
  simp only [path, add_sub_add_comm]
  exact (hm t ht).add measurable_const

private theorem success_local (hd : 0 < δ) (hc : ∀ ω, Continuous (fun t => W t ω))
    (a A : ℝ) : LocalTest W a δ {ω | Success (path W ω) a δ A} := by
  intro m hm
  exact success_measurable hd (path_cont hc) (path_inc hm) A

private theorem missing_local (hd : 0 < δ) (hc : ∀ ω, Continuous (fun t => W t ω))
    {a : ℝ} (s : Site a δ) (A ε : ℝ) : LocalTest W a δ {ω | Missing (path W ω) s A ε} := by
  intro m hm
  exact missing_measurable hd (path_cont hc) (path_inc hm) s A ε

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem LocalTest.meas {E : Set Ω} {a : ℝ} (h : LocalTest W a δ E)
    (hm : ∀ t, Measurable (W t)) : MeasurableSet E :=
  h _ fun _ _ => (hm _).sub (hm _)

private theorem indep_tests (hw : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t))
    (hd : 0 < δ) {E : Fin n → Set Ω}
    (h : ∀ j : Fin n, LocalTest W ((j:ℝ)*(26*δ)) δ (E j)) :
    iIndepSet E P := by
  refine (iIndepSet_iff_meas_biInter (fun j => (h j).meas hm)).mpr ?_
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hlt ih =>
    have hi : i ∉ s := fun h' => (hlt i h').false
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← ih]
    let b := (i:ℝ)*(26*δ)
    have hind : IndepFun (future W b.toNNReal) (past W b.toNNReal) P :=
      hw.indepFun_shift b.toNNReal
    refine (Indep_iff _ _ _).mp ((IndepFun_iff_Indep _ _ _).mp hind) _ _
      (h i).future_meas (MeasurableSet.biInter s.countable_toSet fun j hj => ?_)
    apply (h j).past_meas
    have hji : (j:ℝ)+1 ≤ i := by
      exact_mod_cast (show j.val+1 ≤ i.val from hlt j hj)
    unfold b
    linarith [mul_le_mul_of_nonneg_right hji hd.le]

/-- Both independent families used in the list probability bound, from the
ordinary Brownian finite-dimensional laws and continuous sample paths. -/
theorem block_tests (hw : IsPreBrownianReal W P) (hc : ∀ ω, Continuous (fun t => W t ω))
    (hm : ∀ t, Measurable (W t)) (hd : 0 < δ) :
    (∀ j : Fin n, MeasurableSet {ω | Success (path W ω) ((j:ℝ)*(26*δ)) δ A}) ∧
    iIndepSet (fun j : Fin n => {ω | Success (path W ω) ((j:ℝ)*(26*δ)) δ A}) P ∧
    ∀ s : (j : Fin n) → Site ((j:ℝ)*(26*δ)) δ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      iIndepSet (fun j => {ω | Missing (path W ω) (s j) A ε}) P := by
  refine ⟨fun _ => (success_local hd hc _ _).meas hm, ?_, ?_⟩
  · exact indep_tests hw hm hd fun _ => success_local hd hc _ _
  · intro s ε _ _
    exact indep_tests hw hm hd fun j => missing_local hd hc (s j) _ _

end OracleCount.Knot.Free
