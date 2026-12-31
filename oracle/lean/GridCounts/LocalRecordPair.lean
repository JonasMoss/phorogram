module
public import GridCounts.LocalRecord
import Mathlib.Tactic

/-! # The two window records

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Each record can be
read off the union. Under the Poisson law, disjoint windows have the
product law even when all measurable subsets are observed at once.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem localRecord_pair_law (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℝ≥0)
    {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B) (hd : Disjoint A B) :
    (poissonSample P r).map (fun w => (localRecord A w, localRecord B w)) =
      ((poissonSample P r).map (localRecord A)).prod ((poissonSample P r).map (localRecord B)) := by
  let U : Bool → Set ℝ := fun i => if i then A else B
  have hm : ∀ i, MeasurableSet (U i) := by
    rintro (_|_)
    · exact hb
    · exact ha
  have hp : Pairwise fun i j => Disjoint (U i) (U j) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd.symm
    · exact hd
    · exact (hij rfl).elim
  have hi : iIndepFun (fun i => localRecord (U i)) (poissonSample P r) :=
    independent_regions P r (S := fun i (s : LocalSets) => U i ∩ s.val) hp
      (fun i s => (hm i).inter s.property) (fun _ _ => inter_subset_left)
  exact (hi.indepFun (show true ≠ false by decide)).map_prod_eq_prod_map_map
    (measurable_localRecord ha).aemeasurable (measurable_localRecord hb).aemeasurable

theorem localRecord_pair_factor {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ∃ F : LocalPoints → LocalPoints × LocalPoints, Measurable F ∧
      ∀ w, F (localRecord (A ∪ B) w) = (localRecord A w,localRecord B w) := by
  let read (S : Set ℝ) (hs : MeasurableSet S) (v : LocalPoints) (t : LocalSets) :=
    v ⟨S ∩ t.val,hs.inter t.property⟩
  have hm (S : Set ℝ) (hs : MeasurableSet S) : Measurable (read S hs) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  refine ⟨fun v => (read A ha v,read B hb v),(hm A ha).prodMk (hm B hb),?_⟩
  intro w
  apply Prod.ext <;> funext s
  · change countIn ((A ∪ B) ∩ (A ∩ s.val)) w = countIn (A ∩ s.val) w
    rw [inter_eq_self_of_subset_right (inter_subset_left.trans subset_union_left)]
  · change countIn ((A ∪ B) ∩ (B ∩ s.val)) w = countIn (B ∩ s.val) w
    rw [inter_eq_self_of_subset_right (inter_subset_left.trans subset_union_right)]

end OracleCount.GridCone
