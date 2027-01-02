module
public import GridCounts.StableVisitOrbit
public import GridCounts.StableVisitAdaptiveTail
import Mathlib.Tactic

/-! # Exchange all but a few marks of both witnesses

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At a source sample each allowed mark set can demand its own partner.
The partner must itself admit an allowed mark set, and the same mask
must cover almost all sites in the union of the two sets.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k : ℕ} {u D K J H κ : ℝ} {S : VisitScheme k} {v : Fin k → ℝ}
variable {b V : ℝ} {A : (Fin k → ℝ) → Finset (Fin k) → Prop}

def visitMiss (P R : Finset (Fin k)) (f : Fin k → Bool) :=
  (P ∪ R).filter fun i => f i = false

def VisitScheme.unpaired (S : VisitScheme k) (D b : ℝ)
    (A : (Fin k → ℝ) → Finset (Fin k) → Prop) :=
  {v | ∃ P, A v P ∧ ∀ f R, A (S.flipAt D f v) R → b ≤ ((visitMiss P R f).card:ℝ)}

theorem VisitScheme.unpaired_measurable (S : VisitScheme k) (D b : ℝ)
    (ha : ∀ P, MeasurableSet {v | A v P}) : MeasurableSet (S.unpaired D b A) := by
  simp only [unpaired,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall,imp_iff_not_or,
    Set.ofPred_or]
  refine MeasurableSet.iUnion fun P => (ha P).inter (MeasurableSet.iInter fun f =>
    MeasurableSet.iInter fun R => ?_)
  have hm : Measurable (S.flipAt D f) := ((S.restrict _).preserving D).measurable
  exact ((ha R).preimage hm).compl.union (MeasurableSet.const _)

def visitMarkWeight (P : Finset (Fin k)) (i : Fin k) : ℝ := if i ∈ P then 1 else 0

theorem visit_mark_squares (P : Finset (Fin k)) :
    ∑ i, (visitMarkWeight P i)^2 = (P.card:ℝ) := by
  simp [visitMarkWeight,ite_pow]

theorem visit_miss_weight (P R : Finset (Fin k)) (f g : Fin k → Bool) :
    ((visitMiss P R (fun i => xor (f i) (g i))).card:ℝ) ≤
      ∑ i, if f i = g i then visitMarkWeight P i + visitMarkWeight R i else 0 := by
  have he : visitMiss P R (fun i => xor (f i) (g i)) =
      univ.filter (fun i => i ∈ P ∪ R ∧ f i = g i) := by
    ext i
    cases hf : f i <;> cases hg : g i <;> simp [visitMiss,hf,hg]
  rw [he,← sum_boole]
  refine sum_le_sum fun i _ => ?_
  simp only [mem_union,visitMarkWeight]
  split_ifs <;> first | norm_num; done | tauto

theorem VisitScheme.unpaired_masks (S : VisitScheme k) (v : Fin k → ℝ) (D : ℝ)
    (hb : 0 < b) (hV : 0 < V) (hc : ∀ w P, A w P → (P.card:ℝ) ≤ V) :
    ((univ.filter fun f => v ∈ S.flipAt D f '' S.unpaired D b A).card:ℝ) ≤
      (2:ℝ)^k * exp (-(b^2/(64*V))) := by
  let I := univ.filter fun f => v ∈ S.flipAt D f '' S.unpaired D b A
  have ha (f) (hf : f ∈ I) : ∃ P, A (S.flipAt D f v) P ∧
      ∀ g R, A (S.flipAt D g (S.flipAt D f v)) R → b ≤ ((visitMiss P R g).card:ℝ) := by
    change S.flipAt D f v ∈ S.unpaired D b A
    obtain ⟨w,hw,rfl⟩ := (mem_filter.mp hf).2
    rwa [flipAt,(S.restrict _).involutive D w]
  choose! P hp h using ha
  conv_rhs => lhs; rhs; rw [← Fintype.card_fin k]
  refine visit_cube_adaptive I (fun f => visitMarkWeight (P f)) hb hV ?_ ?_
  · intro f hf
    rw [visit_mark_squares]
    exact hc _ _ (hp f hf)
  intro f hf g hg
  refine le_trans (h f hf (fun i => xor (f i) (g i)) (P g) ?_) (visit_miss_weight _ _ f g)
  unfold flipAt
  rw [swap_masks _ (visitSingleton_disjoint k)]
  simpa [flipAt] using hp g hg

end OracleCount.GridCone
