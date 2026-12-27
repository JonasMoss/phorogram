module
public import Penalised.FastRefreshFrame
import Mathlib.Tactic

/-! An independent pilot chooses coordinates to replace. Decisions can use all exterior and coarse observations. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshPilot
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse RefreshBound RefreshBatch PressureGaussian RefreshFrame
open scoped Classical

abbrev Axis (m : ℕ) := Fin m × Fin 3
abbrev Draw (m : ℕ) := Axis m → ℝ
variable {m : ℕ}

def original (m : ℕ) : Fin m ↪ Axis m :=
  ⟨fun i => (i,0),fun _ _ h => congrArg Prod.fst h⟩

def replaceOn (U : Set (Fin m)) : Equiv.Perm (Axis m) :=
  Equiv.prodCongrRight fun i => if i ∈ U then Equiv.swap 0 1 else Equiv.refl _

structure Pilot (m : ℕ) where
  allowed : Set (Fin m)
  chosen : Draw m → Set (Fin m)
  sub : ∀ x, chosen x ⊆ allowed
  meas : ∀ i, MeasurableSet {x | i ∈ chosen x}
  external : ∀ x y, (∀ i a, i ∉ allowed ∨ a = 2 → x (i,a) = y (i,a)) → chosen x = chosen y

variable (P : Pilot m)

theorem unchanged (x z : Draw m) :
    P.chosen (x ∘ replaceOn (P.chosen z)) = P.chosen x := by
  apply P.external
  intro i a ha
  rw [Function.comp_apply,replaceOn,Equiv.prodCongrRight_apply]
  by_cases hi : i ∈ P.chosen z
  · have he := ha.resolve_left (not_not.mpr (P.sub _ hi))
    simp [hi,he,Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1)]
  simp [hi]

theorem fibre (U : Set (Fin m)) : MeasurableSet {x | P.chosen x = U} := by
  have h : {x | P.chosen x = U} = ⋂ i, {x | i ∈ P.chosen x ↔ i ∈ U} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    exact Set.ext_iff
  rw [h]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ U
  · simpa [hi] using P.meas i
  simpa [hi,compl_ofPred] using (P.meas i).compl

def shuffle : Shuffle (Axis m) where
  pick x := replaceOn (P.chosen x)
  meas e := by
    have h : {x | replaceOn (P.chosen x) = e} =
        ⋃ U : Set (Fin m), ⋃ (_ : replaceOn U = e), {x | P.chosen x = U} := by
      ext x
      simp only [mem_ofPred_eq,mem_iUnion]
      exact ⟨fun hx => ⟨_,hx,rfl⟩,fun ⟨U,hU,hx⟩ => by rw [hx,hU]⟩
    rw [h]
    exact MeasurableSet.iUnion fun U => MeasurableSet.iUnion fun _ => fibre P U
  stable e x := by
    constructor
    · intro h
      have hu := unchanged P x (x ∘ e)
      rw [h] at hu
      rw [← hu,h]
    intro h
    have hu := unchanged P x x
    rw [h] at hu
    rw [hu,h]

theorem deletes (M : Mask (Axis m))
    (hm : ∀ i, ∀ x ∈ M.keep i, i.2 = 0 ∧ i.1 ∈ P.chosen x) :
    Deletes (shuffle P) M (Finset.univ.map (original m)) := by
  rintro ⟨i,a⟩ x hx y hxy k hk
  obtain ⟨ha,hi⟩ := hm _ x hx
  change a = 0 at ha
  subst a
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hk
  have he : P.chosen x = P.chosen y := by
    apply P.external
    intro r b h
    apply hxy
    rintro hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl⟩ := hh
    exact (by decide : (0:Fin 3) ≠ 2) (h.resolve_left (not_not.mpr (P.sub _ hi)))
  change (x ∘ replaceOn (P.chosen x)) (j,0) = (y ∘ replaceOn (P.chosen y)) (j,0)
  rw [← he]
  apply hxy
  rw [replaceOn,Equiv.prodCongrRight_apply]
  by_cases h : j = i
  · subst j
    change i ∈ P.chosen x at hi
    simp [hi]
  simp [h]

end OracleCount.Penalised.Extreme.Fast.RefreshPilot
