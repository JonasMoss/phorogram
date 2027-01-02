module
public import GridCounts.StableVisitOrbit
public import GridCounts.StableVisitCubeTail
import Mathlib.Tactic

/-! # Samples without an almost fully exchanged partner

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Require the partner to lie in the same source event. The count of
exceptional heights is measured against the full exchange. The number
of possible preimages involves only active sites.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k : ℕ} {u D K J H κ : ℝ} {S : VisitScheme k} {v : Fin k → ℝ}

variable {b : ℝ} {E : Set (Fin k → ℝ)}

def VisitScheme.noPartner (S : VisitScheme k) (D b : ℝ) (E : Set (Fin k → ℝ)) :=
  {v ∈ E | ∀ f, S.flipAt D f v ∈ E →
    b ≤ ((visitChanges (S.swap D v) (S.flipAt D f v)).card:ℝ)}

theorem VisitScheme.flipAt_measurable (S : VisitScheme k) (D : ℝ) (f : Fin k → Bool) :
    Measurable (S.flipAt D f) := ((S.restrict _).preserving D).measurable

theorem VisitScheme.noPartner_measurable (S : VisitScheme k) (D b : ℝ)
    (hE : MeasurableSet E) : MeasurableSet (S.noPartner D b E) := by
  unfold noPartner
  rw [Set.ofPred_and]
  refine MeasurableSet.inter hE ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun f => ?_
  have hm := S.flipAt_measurable D f
  have h : Measurable fun v =>
      ((visitChanges (S.swap D v) (S.flipAt D f v)).card:ℝ) := by
    simp only [visitChanges,← sum_boole]
    refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
    have ha := (visitHeights_preserving k).measurable
    exact (measurableSet_eq_fun ((measurable_pi_apply i).comp
      (ha.comp (S.preserving D).measurable)) ((measurable_pi_apply i).comp (ha.comp hm))).compl
  simp only [imp_iff_not_or,Set.ofPred_or]
  exact (hE.preimage hm).compl.union (measurableSet_le measurable_const h)

theorem VisitScheme.noPartner_masks (S : VisitScheme k) (v : Fin k → ℝ)
    (hu : 0 < u) (hb : 0 < b) (hJ : 0 < J) (h : ∀ w ∈ E, S.fits u D K J H κ w) :
    ((univ.filter fun f => v ∈ S.flipAt D f '' S.noPartner D b E).card:ℝ) ≤
      (2:ℝ)^k * exp (-(b^2/(2*J))) := by
  let A := univ.filter fun f => v ∈ S.flipAt D f '' S.noPartner D b E
  have ha (f) (hf : f ∈ A) : S.flipAt D f v ∈ S.noPartner D b E := by
    obtain ⟨w,hw,rfl⟩ := (mem_filter.mp hf).2
    rwa [flipAt,(S.restrict _).involutive D w]
  conv_rhs => lhs; rhs; rw [← Fintype.card_fin k]
  refine visit_cube_tail A (S.weight D v) hb hJ (fun i => ?_) ?_ ?_
  · unfold weight
    split <;> norm_num
  · rintro ⟨f,hf⟩
    rw [flipAt_weight S D v f]
    exact (h _ (ha f hf).1).changes hu
  intro f hf g hg
  rw [← flipAt_distance]
  have he : S.flipAt D (fun i => xor (f i) (g i)) (S.flipAt D f v) = S.flipAt D g v := by
    unfold flipAt
    rw [swap_masks _ (visitSingleton_disjoint k)]
    simp
  have hh := (ha f hf).2 (fun i => xor (f i) (g i))
  rw [he] at hh
  exact hh (ha g hg).1

end OracleCount.GridCone
