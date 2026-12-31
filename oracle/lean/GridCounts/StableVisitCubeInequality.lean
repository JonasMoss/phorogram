module
public import GridCounts.StableVisitCubeOption
import Mathlib.Tactic

/-! # An entropy inequality on the full exchange cube

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Transfer both mask families together along equivalences of finite
index sets. The empty cube contains only the empty mask.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem visit_slack_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Finset (β → Bool)) (F : (β → Bool) → ℝ) :
    let E := e.arrowCongr (Equiv.refl Bool)
    visitSlack (A.map E.symm.toEmbedding) (fun f => F (E f)) = visitSlack A F := by
  intro E
  simp [visitSlack,visitAvg,sum_map,Fintype.card_congr e]

theorem visit_cube_inequality : ∀ (ι : Type*) [Fintype ι], visitCubeInequality ι := by
  apply Fintype.induction_empty_option
  · intro α β _ e ih A B F G W V ha hb h
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    let E := e.arrowCongr (Equiv.refl Bool)
    rw [← visit_slack_equiv e A F,← visit_slack_equiv e B G]
    refine ih _ _ _ _ (fun f i => W (E f) (e i)) (fun g i => V (E g) (e i))
      ha.map hb.map ?_
    intro f hf g hg
    obtain ⟨f,hf',rfl⟩ := mem_map.mp hf
    obtain ⟨g,hg',rfl⟩ := mem_map.mp hg
    have hh := h f hf' g hg'
    rw [← e.sum_comp] at hh
    have he' (f : β → Bool) (x : α) : (e.arrowCongr (Equiv.refl Bool)).symm f x = f (e x) := rfl
    simp only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply,E,he']
    exact hh
  · intro A B F G W V ha hb h
    obtain ⟨f,hf⟩ := ha
    obtain ⟨g,hg⟩ := hb
    have ha' : A = {f} := by
      ext y
      rw [Subsingleton.elim y f]
      simp [hf]
    have hb' : B = {g} := by
      ext y
      rw [Subsingleton.elim y g]
      simp [hg]
    have hh := h f hf g hg
    rw [ha',hb']
    simpa [visitSlack,visitAvg,visitLogCost] using hh
  · exact fun _ _ ih => visit_cube_option ih

end OracleCount.GridCone
