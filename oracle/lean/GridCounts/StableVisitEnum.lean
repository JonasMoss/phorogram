module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # Enumerating selected indices with bounded gaps

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
List the selected indices in order. Consecutive entries inherit the
gap bound because every selected index occurs in the list.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_enum {U : Finset ℕ} {j P : ℕ} (hj : 0 < j) (h0 : 0 ∈ U) (he : j ∈ U)
    (hs : U ⊆ range (j+1))
    (hg : ∀ a ∈ U, ∀ b ∈ U, a < b → (∀ n ∈ U, a < n → n < b → False) → b ≤ a+P) :
    ∃ m : ℕ, 1 ≤ m ∧ m+1 = U.card ∧ ∃ σ : ℕ → ℕ, σ 0 = 0 ∧ σ m = j ∧
      (∀ i < m, σ i < σ (i+1) ∧ σ (i+1) ≤ σ i + P) ∧
      ∀ n, n ∈ U ↔ ∃ i ≤ m, σ i = n := by
  have hc := card_pos.mpr (show U.Nonempty from ⟨0,h0⟩)
  let m := U.card - 1
  have hm : m+1 = U.card := Nat.sub_add_cancel hc
  let e := U.orderIsoOfFin hm.symm
  let σ (i : ℕ) := (e ⟨min i m,Nat.lt_succ_of_le (min_le_right _ _)⟩).val
  have hu (i) : σ i ∈ U := (e _).property
  have hmem (n) : n ∈ U ↔ ∃ i ≤ m, σ i = n := by
    constructor
    · intro hn
      obtain ⟨i,hi⟩ := e.surjective ⟨n,hn⟩
      have h := Nat.le_of_lt_succ i.isLt
      refine ⟨i.val,h,?_⟩
      unfold σ
      simp only [min_eq_left h,Fin.eta,hi]
    rintro ⟨i,_,rfl⟩
    exact hu i
  have hmono : Monotone σ := fun _ _ h => e.monotone (Fin.mk_le_mk.mpr (min_le_min h le_rfl))
  obtain ⟨a,_,ha⟩ := (hmem _).mp h0
  obtain ⟨b,hb,hb'⟩ := (hmem _).mp he
  have hl : σ 0 = 0 := Nat.eq_zero_of_le_zero ((hmono (Nat.zero_le a)).trans_eq ha)
  have hr : σ m = j := le_antisymm (Nat.le_of_lt_succ (mem_range.mp (hs (hu m))))
    (hb'.symm.trans_le (hmono hb))
  have hp : 1 ≤ m := by
    by_contra! h
    rw [show m = 0 by omega,hl] at hr
    exact hj.ne hr
  refine ⟨m,hp,hm,σ,hl,hr,?_,hmem⟩
  intro i hi
  have lt : σ i < σ (i+1) := e.strictMono (Fin.mk_lt_mk.mpr (by
    rw [min_eq_left hi.le,min_eq_left hi]
    exact Nat.lt_succ_self _))
  refine ⟨lt,hg _ (hu i) _ (hu (i+1)) lt ?_⟩
  intro n hn h₁ h₂
  obtain ⟨l,_,rfl⟩ := (hmem _).mp hn
  exact (le_or_gt l i).elim (fun h => h₁.not_ge (hmono h)) (fun h => h₂.not_ge (hmono h))

end OracleCount.GridCone
