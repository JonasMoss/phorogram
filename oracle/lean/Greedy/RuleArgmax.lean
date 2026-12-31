import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# A measurable place of the maximum

A function that is continuous in x on [0,1] and measurable in ω has a maximum whose leftmost place is a
measurable function of ω. This is how a greedy cut is chosen from the sample.
-/

open Set
noncomputable section
namespace GreedyRule

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The leftmost place of the maximum on [0,1] is measurable. -/
theorem argmax_meas {F : Ω → ℝ → ℝ} (hm : ∀ x, Measurable fun ω => F ω x)
    (hc : ∀ ω, ContinuousOn (F ω) (Icc 0 1)) :
    ∃ s : Ω → ℝ, Measurable s ∧ ∀ ω, s ω ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc (0:ℝ) 1, F ω x ≤ F ω (s ω) := by
  let A (ω : Ω) : Set ℝ := {y ∈ Icc (0:ℝ) 1 | ∀ x ∈ Icc (0:ℝ) 1, F ω x ≤ F ω y}
  have hne : ∀ ω, (A ω).Nonempty := fun ω => by
    obtain ⟨y, hy, h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) (hc ω)
    exact ⟨y, hy, fun x hx => h hx⟩
  have hbd : ∀ ω, BddBelow (A ω) := fun ω => ⟨0, fun y hy => hy.1.1⟩
  have hcl : ∀ ω, IsClosed (A ω) := fun ω => by
    obtain ⟨y, hy, h⟩ := hne ω
    have e : A ω = Icc (0:ℝ) 1 ∩ F ω ⁻¹' Ici (F ω y) := by
      ext z
      exact ⟨fun hz => ⟨hz.1, hz.2 y hy⟩, fun hz => ⟨hz.1, fun x hx => (h x hx).trans hz.2⟩⟩
    rw [e]
    exact (hc ω).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hs : ∀ ω, sInf (A ω) ∈ A ω := fun ω => (hcl ω).csInf_mem (hne ω) (hbd ω)
  refine ⟨fun ω => sInf (A ω), ?_, hs⟩
  refine measurable_of_Iic fun t => ?_
  by_cases h0 : t < 0
  · have e : (fun ω => sInf (A ω)) ⁻¹' Iic t = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => absurd ((hs ω).1.1.trans hω) h0.not_ge
    rw [e]; exact MeasurableSet.empty
  by_cases h1 : 1 ≤ t
  · have e : (fun ω => sInf (A ω)) ⁻¹' Iic t = univ := eq_univ_of_forall fun ω => (hs ω).1.2.trans h1
    rw [e]; exact MeasurableSet.univ
  rw [not_lt] at h0
  rw [not_le] at h1
  let d : ℕ → Icc (0:ℝ) 1 := TopologicalSpace.denseSeq _
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hT : ∀ y ∈ Icc (0:ℝ) 1, t*y ∈ Icc (0:ℝ) 1 := fun y hy =>
    ⟨mul_nonneg h0 hy.1, (mul_le_of_le_one_right h0 hy.2).trans h1.le⟩
  have e : (fun ω => sInf (A ω)) ⁻¹' Iic t =
      ⋂ i : ℕ, ⋂ m : ℕ, ⋃ j : ℕ, {ω | F ω (d i) - 1/((m:ℝ)+1) < F ω (t*d j)} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_iUnion, mem_ofPred_eq]
    have hct : Continuous fun y : Icc (0:ℝ) 1 => F ω (t*y) :=
      ContinuousOn.comp_continuous (hc ω) (by fun_prop) fun y => hT y y.2
    constructor
    · intro hst i m
      obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Icc (0:ℝ) 1, t*y = sInf (A ω) := by
        rcases h0.eq_or_lt with h | h
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mul_zero]; exact le_antisymm (hs ω).1.1 (hst.trans_eq h.symm)⟩
        · refine ⟨sInf (A ω)/t, ⟨div_nonneg (hs ω).1.1 h0, (div_le_one h).mpr hst⟩, by field_simp⟩
      have h2 : F ω (d i) - 1/((m:ℝ)+1) < F ω (t*y) := by
        rw [hy']; have := (hs ω).2 _ (d i).2; have h3 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
        linarith
      obtain ⟨j, hj⟩ := hd.exists_mem_open (isOpen_Ioi.preimage hct) ⟨⟨y, hy⟩, h2⟩
      exact ⟨j, hj⟩
    · intro h
      obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hct.continuousOn
      have h2 : ∀ i, F ω (d i) ≤ F ω (t*y) := fun i => by
        refine le_of_forall_pos_lt_add fun ε hε => ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨j, hj⟩ := h i m
        have : F ω (t*d j) ≤ F ω (t*y) := hy (mem_univ _)
        linarith
      have h3 : t*y ∈ A ω := by
        refine ⟨hT y y.2, fun x hx => ?_⟩
        by_contra hx'
        have hcc : Continuous fun y : Icc (0:ℝ) 1 => F ω y := (continuousOn_iff_continuous_domRestrict.mp (hc ω))
        obtain ⟨i, hi⟩ := hd.exists_mem_open (isOpen_Ioi.preimage hcc) ⟨⟨x, hx⟩, not_le.mp hx'⟩
        exact (h2 i).not_gt hi
      exact (csInf_le (hbd ω) h3).trans (mul_le_of_le_one_right h0 y.2.2)
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun j =>
    measurableSet_lt ((hm _).sub_const _) (hm _)

end GreedyRule
