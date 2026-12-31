module
public import GridCounts.StableVisitSwap
import Mathlib.Tactic

/-! # Simultaneous vertical swaps with fixed anchors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Split off the coordinates outside S. With these heights fixed, the
remaining map is a product of one-dimensional volume-preserving maps.
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_fiber_preserving {k : ℕ} (S : Set (Fin k)) (F : (Fin k → ℝ) → Fin k → ℝ → ℝ)
    (hmeas : ∀ i, Measurable (fun p : (Fin k → ℝ) × ℝ => F p.1 i p.2))
    (hpres : ∀ v i, MeasurePreserving (F v i) volume volume)
    (hfix : ∀ v w, (∀ i ∉ S, v i = w i) → F v = F w)
    (hid : ∀ i ∉ S, ∀ v z, F v i z = z) :
    MeasurePreserving (fun v i => F v i (v i)) volume volume := by
  classical
  let p := fun i => i ∉ S
  let X := Subtype p → ℝ
  let Y := {i // ¬ p i} → ℝ
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => ℝ) p
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin k => ℝ) p
  let g (a : X) (y : Y) : Y := fun i => F (e.symm (a,y)) i (y i)
  have hg : Measurable (Function.uncurry g) := by
    refine Measurable.of_eval fun i => ?_
    exact (hmeas i).comp (e.symm.measurable.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hg' (a : X) : MeasurePreserving (g a) volume volume := by
    have eq : g a = fun (y : Y) (i : {i // ¬ p i}) => F (e.symm (a,0)) i (y i) := by
      funext y i
      unfold g
      suffices F (e.symm (a,y)) = F (e.symm (a,0)) by rw [this]
      apply hfix
      intro j hj
      change (e (e.symm (a,y))).1 ⟨j,hj⟩ = (e (e.symm (a,0))).1 ⟨j,hj⟩
      rw [e.apply_symm_apply,e.apply_symm_apply]
    rw [eq]
    exact volume_preserving_pi (f := fun i : {i // ¬ p i} => F (e.symm (a,0)) i)
      (fun i => hpres _ i)
  have hp : MeasurePreserving (fun q : X × Y => (q.1,g q.1 q.2)) volume volume :=
    (MeasurePreserving.id volume).skew_product hg (Filter.Eventually.of_forall fun a => (hg' a).map_eq)
  have eq : e.symm ∘ (fun q : X × Y => (q.1,g q.1 q.2)) ∘ e = fun v i => F v i (v i) := by
    funext v
    apply e.injective
    rw [Function.comp_apply,Function.comp_apply,e.apply_symm_apply]
    refine Prod.ext (funext fun i => (hid i i.property v _).symm) ?_
    funext i
    change F (e.symm (e v)) i (v i) = F v i (v i)
    rw [e.symm_apply_apply]
  rw [← eq]
  exact (he.symm e).comp (hp.comp he)

end OracleCount.GridCone
