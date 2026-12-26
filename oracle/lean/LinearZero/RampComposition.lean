module

public import LinearZero.RampGapStart
public import LinearZero.RampSplit

/-!
# The occupied part of a fixed-composition minimum

Deleting an empty interval after an occupied bin and giving its width
to that bin preserves all positive increments. For the ramp this strictly
decreases the loss. Empty intervals at the start can be left in place.
-/

noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral

open FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {P : List Knot} {e : ℝ}
  {p q r : Knot} {u v : List Knot}

theorem composition_join (u : List Knot) (p : Knot) (v : List Knot) :
    composition (u ++ p :: v) = composition (u ++ [p]) ++ composition (p :: v) := by
  unfold composition
  induction u with
  | nil => simp [increments]
  | cons x u ih =>
    cases u with
    | nil =>
      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil]
      simp only [increments]
      split <;> simp
    | cons y u =>
      simp only [List.cons_append,List.map_cons] at ih ⊢
      simp only [increments, ih]
      split <;> rfl

theorem composition_remove_empty (u : List Knot) (p q r : Knot) (v : List Knot)
    (h : q.2 = r.2) :
    composition (u ++ p :: r :: v) = composition (u ++ p :: q :: r :: v) := by
  rw [composition_join u p,composition_join u p (q :: r :: v)]
  congr 1
  simp only [composition,List.map_cons,h]
  simp only [increments,lt_self_iff_false,ite_false]

/-- A candidate which also minimizes within its own composition. -/
structure Minimum (X : Fin n → ℝ) (e : ℝ) (P : List Knot) : Prop extends Candidate X e P where
  best : ∀ S, IsPartition X S → composition S = composition P → loss ramp n P ≤ loss ramp n S

theorem Minimum.occupied (hn : 0 < n) (h : Minimum X e P)
    (u : List Knot) (p q : Knot) (v : List Knot)
    (eq : P = u ++ p :: q :: v) (hq : 0 < q.2) : p.2 < q.2 := by
  induction u using List.reverseRecOn generalizing p q v with
  | nil =>
    have hz := h.feasible.first
    simp only [eq,List.nil_append,List.head?_cons,Option.some.injEq] at hz
    rw [hz]
    exact hq
  | append_singleton u r ih =>
    rw [List.append_assoc,List.singleton_append] at eq
    have hp : IsPartition X (u ++ r :: p :: q :: v) := eq ▸ h.feasible
    have hq' : IsPartition X ((u ++ [r]) ++ p :: q :: v) := by simpa using hp
    obtain ⟨r0,rp,_,_⟩ := step hp
    obtain ⟨_,pq,q1,le⟩ := step hq'
    refine lt_of_le_of_ne le fun he => ?_
    have hr := ih r p (q :: v) eq (he.symm ▸ hq)
    have hl := h.best _ hp.remove ((composition_remove_empty u r p q v he).trans
      (congrArg composition eq.symm))
    rw [eq,loss_insert] at hl
    have cut := cut_ramp hn r0 rp pq q1
    rw [height_empty he,zero_sub] at cut
    have H := height_pos hn rp hr
    have frac := div_pos (mul_pos (sub_pos.mpr rp) (sub_pos.mpr pq)) (sub_pos.mpr (rp.trans pq))
    have neg := mul_neg_of_pos_of_neg frac (mul_neg_of_neg_of_pos (neg_neg_of_pos H)
      (show 0 < 2 * (q.1-r.1) - -height n r p by linarith))
    linarith only [hl,cut,neg]

theorem prefix_zero (h : IsPartition X (u ++ p :: v)) (hp : p.2 = 0) :
    composition (u ++ [p]) = [] := by
  induction u using List.reverseRecOn generalizing p v with
  | nil => rfl
  | append_singleton u r ih =>
    rw [List.append_assoc,List.singleton_append] at h ⊢
    have le := (step h).2.2.2
    rw [composition_join,ih h (by omega)]
    simp [composition,increments,hp]

theorem prefix_step (u : List Knot) (lt : p.2 < q.2) :
    composition (u ++ [p,q]) = composition (u ++ [p]) ++ [q.2-p.2] := by
  rw [composition_join]
  simp [composition,increments,lt]

end LinearZero.GapIntegral
