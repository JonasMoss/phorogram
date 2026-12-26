module

public import PseudoRegular.PhaseFine
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open Finset

/-- Choose one actual admissible run for each occupied label. -/
theorem phase_select {α : Type*} {N : ℕ} (S : α → Prop) (f : α → Fin N) :
    ∃ (T : Finset α) (p : α → α), T.card ≤ N ∧ (∀ r ∈ T, S r) ∧
      ∀ r, S r → p r ∈ T ∧ f r = f (p r) := by
  classical
  let I := univ.filter (fun i => ∃ r, S r ∧ f r = i)
  have he (i : I) : ∃ r, S r ∧ f r = i.val := (mem_filter.mp i.property).2
  choose q hq using he
  have hi (r : α) (hr : S r) : f r ∈ I := mem_filter.mpr ⟨mem_univ _,r,hr,rfl⟩
  let p := fun r => if h : S r then q ⟨f r,hi r h⟩ else r
  refine ⟨univ.image q,p,?_,?_,?_⟩
  · apply card_image_le.trans
    rw [card_univ,Fintype.card_coe]
    exact (card_filter_le _ _).trans (by simp)
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact (hq i).1
  intro r hr
  simp only [p,hr]
  exact ⟨mem_image_of_mem q (mem_univ _),(hq ⟨f r,hi r hr⟩).2.symm⟩

end OracleCount.PseudoRegular
