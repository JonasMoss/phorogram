module
public import HaarRisk.RecursiveModel
public import HaarRisk.Fractions
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic

/-! A common profile statement for lattice and nonlattice split families.
Passing to any legal descendant block preserves the asymptotic phase. -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
variable {S : Finset ℝ}

theorem SplitField.exists_profile {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : SplitField μ S) [IsProbabilityMeasure μ] (hne : S.Nonempty) :
    ∃ P : ℝ → ℝ, Continuous P ∧
      (∀ a ∈ AddSubgroup.closure (logSteps S), ∀ x, P (x+a) = P x) ∧
      Tendsto (fun x => F.risk x-P x) atTop (𝓝 0) := by
  let H := AddSubgroup.closure (logSteps S)
  rcases H.dense_or_isCyclic with hd|hc
  · obtain ⟨L,hL⟩ := F.dense_limit hne hd
    exact ⟨fun _ => L,continuous_const,fun _ _ _ => rfl,by simpa using hL.sub_const L⟩
  obtain ⟨s,hs⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp hc
  have h0 : s ≠ 0 := by
    obtain ⟨a,ha⟩ := (F.delay hne).active
    have hin : a ∈ AddSubgroup.zmultiples s := by rw [hs]; exact AddSubgroup.subset_closure ha
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hin
    have hp := (F.delay hne).pos _ ha
    intro he
    simp [he] at hp
  have heq : H = AddSubgroup.zmultiples |s| := by
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h,hs]
    · rw [abs_of_nonpos h,AddSubgroup.zmultiples_neg,hs]
  obtain ⟨P,hc,hp,ht⟩ := F.lattice_profile hne (abs_pos.mpr h0) heq
  refine ⟨P,hc,?_,ht⟩
  intro a ha
  change a ∈ H at ha
  rw [heq] at ha
  obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  exact hp.zsmul n

theorem legal_log_of_mem {η l r : ℝ} {T : Tree} (hv : T.Valid η l r)
    (ha : T.Allowed (fractionCuts S) l r)
    (hl : log (r-l) ∈ AddSubgroup.closure (logSteps S))
    (e : ℝ × ℝ) (he : e ∈ T.bins l r) :
    log (e.2-e.1) ∈ AddSubgroup.closure (logSteps S) := by
  induction T generalizing l r with
  | leaf =>
    rw [Tree.bins,Finset.mem_singleton] at he
    exact he.symm ▸ hl
  | split t L R ih jh =>
    have hw := sub_pos.mpr hv.lt
    rw [Tree.Valid] at hv
    rw [Tree.Allowed] at ha
    rw [Tree.bins,Finset.mem_union] at he
    obtain ⟨p,hp,ht⟩ := Finset.mem_image.mp ha.1
    have child (q : ℝ) (hq : -log q ∈ logSteps S) (hpos : 0 < q*(r-l)) :
        log (q*(r-l)) ∈ AddSubgroup.closure (logSteps S) := by
      have hn : q ≠ 0 := left_ne_zero_of_mul hpos.ne'
      rw [log_mul hn hw.ne']
      exact AddSubgroup.add_mem _ ((AddSubgroup.neg_mem_iff _).mp
        (AddSubgroup.subset_closure hq)) hl
    rcases he with he|he
    · refine ih hv.2.2.2.2.1 ha.2.1 ?_ he
      have heq : t-l = p*(r-l) := by linarith
      rw [heq]
      exact child p ⟨p,hp,Or.inl rfl⟩ (heq ▸ sub_pos.mpr hv.1)
    · refine jh hv.2.2.2.2.2 ha.2.2 ?_ he
      have heq : r-t = (1-p)*(r-l) := by linarith
      rw [heq]
      exact child (1-p) ⟨p,hp,Or.inr rfl⟩ (heq ▸ sub_pos.mpr hv.2.1)

theorem legal_log {η : ℝ} {T : Tree} (hv : T.Valid η 0 1)
    (ha : T.Allowed (fractionCuts S) 0 1) (e : ℝ × ℝ) (he : e ∈ T.bins 0 1) :
    log (e.2-e.1) ∈ AddSubgroup.closure (logSteps S) :=
  legal_log_of_mem hv ha (by simp) e he

end OracleCount.HaarRisk
