import PricedTree.Field

/-! # Independent data at the nodes of a binary tree

Every node of the infinite binary tree carries an independent draw from ν. The draw at the root and
the two subtrees are independent, and each subtree has the law of the whole. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts
variable {X : Type*} [MeasurableSpace X]

/-- One datum at every node. A node is the list of left and right turns from the root. -/
abbrev Tree (X : Type*) := List Bool → X

/-- Independent draws from ν. -/
def treeLaw (ν : Measure X) [IsProbabilityMeasure ν] : Measure (Tree X) := Measure.infinitePi fun _ => ν

variable (ν : Measure X) [IsProbabilityMeasure ν]
instance : IsProbabilityMeasure (treeLaw ν) := by unfold treeLaw; infer_instance

/-- The data below the left (false) or right (true) child of the root. -/
def below (b : Bool) (V : Tree X) : Tree X := fun v => V (b :: v)

@[fun_prop] theorem below_meas (b : Bool) : Measurable (below (X := X) b) :=
  Measurable.of_eval fun v => measurable_pi_apply (b :: v)

/-- Put a root and two trees together. -/
def join (p : X × Tree X × Tree X) : Tree X
  | [] => p.1
  | false :: v => p.2.1 v
  | true :: v => p.2.2 v

@[fun_prop] theorem join_meas : Measurable (join (X := X)) := Measurable.of_eval fun v => by
  rcases v with _ | ⟨b, v⟩
  · exact measurable_fst
  · cases b
    · exact (measurable_pi_apply v).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply v).comp (measurable_snd.comp measurable_snd)

omit [MeasurableSpace X] in
@[simp] theorem join_root (p : X × Tree X × Tree X) : join p [] = p.1 := rfl
omit [MeasurableSpace X] in
@[simp] theorem join_false (p : X × Tree X × Tree X) : below false (join p) = p.2.1 := rfl
omit [MeasurableSpace X] in
@[simp] theorem join_true (p : X × Tree X × Tree X) : below true (join p) = p.2.2 := rfl

/-- The root and the two subtrees are independent, and each subtree has the law of the whole. -/
theorem split : MeasurePreserving join (ν.prod ((treeLaw ν).prod (treeLaw ν))) (treeLaw ν) := by
  refine ⟨join_meas, ?_⟩
  unfold treeLaw
  refine Measure.eq_infinitePi _ fun s u hu => ?_
  classical
  rw [Measure.map_apply join_meas (MeasurableSet.pi s.countable_toSet hu), PricedTree.prod_split s]
  have e : join ⁻¹' Set.pi s u = (if [] ∈ s then u [] else univ) ×ˢ
      (Set.pi (PricedTree.below false s) (fun v => u (false :: v)) ×ˢ
        Set.pi (PricedTree.below true s) (fun v => u (true :: v))) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, PricedTree.mem_below]
    constructor
    · intro h
      refine ⟨?_, fun v hv => h _ hv, fun v hv => h _ hv⟩
      split_ifs with h0
      · exact h _ h0
      · trivial
    · rintro ⟨h0, h1, h2⟩ v hv
      rcases v with _ | ⟨b, v⟩
      · rwa [ite_eq_left hv] at h0
      · cases b
        exacts [h1 v hv, h2 v hv]
  rw [e, Measure.prod_prod, Measure.prod_prod,
    Measure.infinitePi_pi _ fun v hv => hu _ (PricedTree.mem_below.mp hv),
    Measure.infinitePi_pi _ fun v hv => hu _ (PricedTree.mem_below.mp hv)]
  congr 1
  split_ifs <;> simp

/-- The root and one subtree. -/
theorem side (b : Bool) : MeasurePreserving (fun V : Tree X => (V [], below b V)) (treeLaw ν)
    (ν.prod (treeLaw ν)) := by
  have hm : Measurable fun V : Tree X => (V [], below b V) := (measurable_pi_apply []).prodMk (below_meas b)
  refine ⟨hm, ?_⟩
  calc _ = (ν.prod ((treeLaw ν).prod (treeLaw ν))).map ((fun V : Tree X => (V [], below b V)) ∘ join) := by
        rw [← Measure.map_map hm join_meas, (split ν).map_eq]
    _ = _ := by
        cases b
        · exact ((MeasurePreserving.id ν).prod
            (measurePreserving_fst (μ := treeLaw ν) (ν := treeLaw ν))).map_eq
        · exact ((MeasurePreserving.id ν).prod
            (measurePreserving_snd (μ := treeLaw ν) (ν := treeLaw ν))).map_eq

/-- What holds for almost every draw holds at all nodes. -/
theorem all_nodes {p : X → Prop} (h : ∀ᵐ x ∂ν, p x) : ∀ᵐ V ∂treeLaw ν, ∀ v, p (V v) :=
  ae_all_iff.mpr fun v => (measurePreserving_eval_infinitePi (fun _ : List Bool => ν) v).quasiMeasurePreserving.ae h

end OracleCount.RandomCuts
