module

public import PseudoRegular.WindowIndep
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # Localizing a triple at the first hit of a level -/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}


local notation "Path" => C(unitInterval, ℝ)

/-- First level hit in unit time, with the right endpoint as fallback. -/
def firstAt (b : ℝ) (f : Path) : ℝ :=
  sInf (insert 1 (Subtype.val '' {u : unitInterval | f u = b}))

theorem firstAt_least (b : ℝ) (f : Path) :
    IsLeast (insert 1 (Subtype.val '' {u : unitInterval | f u = b})) (firstAt b f) := by
  have hc : IsCompact (insert 1 (Subtype.val '' {u : unitInterval | f u = b})) :=
    ((isClosed_eq f.continuous continuous_const).isCompact.image continuous_subtypeVal).insert _
  exact ⟨hc.sInf_mem (insert_nonempty _ _),fun _ hx => csInf_le hc.bddBelow hx⟩

theorem firstAt_mem (b : ℝ) (f : Path) : firstAt b f ∈ unitInterval := by
  have h := (firstAt_least b f).1
  rcases h with h1 | ⟨u,-,hu⟩
  · rw [h1]; exact ⟨zero_le_one,le_rfl⟩
  rw [←hu]
  exact u.property

theorem firstAt_meas (b : ℝ) : Measurable (firstAt b) := by
  refine measurable_of_Iic fun a => ?_
  let S := {p : Path × unitInterval | (p.1 p.2 = b ∨ p.2.val = 1) ∧ p.2.val ≤ a}
  have hc : IsClosed S := by
    have h1 : IsClosed {p : Path × unitInterval | p.1 p.2 = b} :=
      isClosed_eq (continuous_fst.eval continuous_snd) continuous_const
    have h2 : IsClosed {p : Path × unitInterval | p.2.val = 1} :=
      isClosed_eq (continuous_subtypeVal.comp continuous_snd) continuous_const
    have h3 : IsClosed {p : Path × unitInterval | p.2.val ≤ a} :=
      isClosed_le (continuous_subtypeVal.comp continuous_snd) continuous_const
    exact (h1.union h2).inter h3
  have he : firstAt b ⁻¹' Iic a = Prod.fst '' S := by
    ext f
    change firstAt b f ≤ a ↔ _
    constructor
    · intro h
      have hm := (firstAt_least b f).1
      rcases hm with h1 | ⟨u,hb,hu⟩
      · refine ⟨(f,1),⟨Or.inr rfl,?_⟩,rfl⟩
        rwa [h1] at h
      · exact ⟨(f,u),⟨Or.inl hb,hu.le.trans h⟩,rfl⟩
    · rintro ⟨⟨f,u⟩,⟨hb,hu⟩,rfl⟩
      refine le_trans ((firstAt_least b f).2 ?_) hu
      exact hb.elim (fun h => Or.inr ⟨u,h,rfl⟩) Or.inl
  rw [he]
  exact (isClosedMap_fst_of_compactSpace S hc).measurableSet

/-- In relative coordinates of the future interval, the first hit z
sets the spacing constraint and c is the required level. -/
def futurePairEvent (t : ℝ) : Set ((ℝ × ℝ) × Path) :=
  {p | ∃ u v : unitInterval, 0 < u.val ∧
    t + (1-t)*v.val = 2*(t + (1-t)*u.val) - p.1.1 ∧
    p.2 u = p.1.2 ∧ p.2 v = p.1.2}

theorem futurePairEvent_meas (t : ℝ) : MeasurableSet (futurePairEvent t) := by
  let S := fun q : {q : ℚ // 0 < q} =>
    {p : ((ℝ × ℝ) × Path) × (unitInterval × unitInterval) |
      (q.val : ℝ) ≤ p.2.1.val ∧
      t + (1-t)*p.2.2.val = 2*(t + (1-t)*p.2.1.val) - p.1.1.1 ∧
      p.1.2 p.2.1 = p.1.1.2 ∧ p.1.2 p.2.2 = p.1.1.2}
  have hc (q) : IsClosed (S q) := by
    have h1 : IsClosed {p : ((ℝ × ℝ) × Path) × (unitInterval × unitInterval) |
        (q.val : ℝ) ≤ p.2.1.val} := isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {p : ((ℝ × ℝ) × Path) × (unitInterval × unitInterval) |
        t + (1-t)*p.2.2.val = 2*(t + (1-t)*p.2.1.val) - p.1.1.1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h3 : IsClosed {p : ((ℝ × ℝ) × Path) × (unitInterval × unitInterval) |
        p.1.2 p.2.1 = p.1.1.2} := isClosed_eq (by fun_prop) (by fun_prop)
    have h4 : IsClosed {p : ((ℝ × ℝ) × Path) × (unitInterval × unitInterval) |
        p.1.2 p.2.2 = p.1.1.2} := isClosed_eq (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter (h3.inter h4))
  have he : futurePairEvent t = ⋃ q, Prod.fst '' S q := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨u,v,hu,hv⟩
      obtain ⟨q,hq,hqu⟩ := exists_rat_btwn hu
      exact ⟨⟨q,by exact_mod_cast hq⟩,⟨p,u,v⟩,⟨hqu.le,hv⟩,rfl⟩
    · rintro ⟨q,⟨p,u,v⟩,⟨hu,hv⟩,rfl⟩
      exact ⟨u,v,lt_of_lt_of_le (by exact_mod_cast q.property) hu,hv⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => (isClosedMap_fst_of_compactSpace _ (hc q)).measurableSet

end OracleCount.PseudoRegular
