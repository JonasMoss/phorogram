module

public import TameBins.GapBaseRow
import Mathlib.Tactic

/-!
# Knots with a force are observations, and rows in a list

`obs_of_force`: an inner knot of a best core with a force lies at an observation. `list_row`: the knots
of a list between two of its knots, as a sequence.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Base
open FreeCuts (Knot below upto cutLoss)
open Gap (IsBest hasDerivAt_cutLoss)
open Rigid (force)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s u v : List Knot} {p q z : Knot}

/-- **A knot with a force lies at an observation.** -/
theorem obs_of_force (hf : Density f) (hD : D.OrdConnected) (hn : 0 < n)
    (h : IsBest f D X (u ++ p :: z :: q :: v)) (hc : ContinuousAt f z.1)
    (hφ : force f n p z q ≠ 0) : ∃ i, X i = z.1 := by
  have hch := h.1.chain
  rw [Steps, List.isChain_append] at hch
  simp only [List.isChain_cons_cons] at hch
  have h1 : p.1 < z.1 := hch.2.1.1.1
  have h2 : z.1 < q.1 := hch.2.1.2.1.1
  have hz := h.1.count z (by simp)
  have hd := hasDerivAt_cutLoss hf hn hc h1 h2
  have near : ∀ᶠ t in 𝓝 z.1, p.1 < t ∧ t < q.1 := (lt_mem_nhds h1).and (gt_mem_nhds h2)
  have old : ∀ a ∈ u ++ p :: q :: v, below X a.1 ≤ a.2 ∧ a.2 ≤ upto X a.1 := fun a ha =>
    h.1.count a (by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto)
  by_contra! hne
  have he : upto X z.1 ≤ below X z.1 := by
    refine Finset.card_le_card fun i => ?_
    simpa using fun hi => lt_of_le_of_ne hi (hne i)
  have alone {t : ℝ} (ht : p.1 < t ∧ t < q.1) (hct : below X t ≤ z.2 ∧ z.2 ≤ upto X t)
      (hl : cutLoss f n p q z t < cutLoss f n p q z z.1) : False := by
    have := h.2 _ (h.1.move hD ht.1 ht.2 old hct)
    rw [Rigid.loss_move u v p z q t] at this
    linarith
  rcases hφ.lt_or_gt with hφ | hφ
  · obtain ⟨t, a, b, c⟩ := ((Rigid.lt_right hd hφ).and ((FreeCuts.upto_right X z.1).and
      (near.filter_mono nhdsWithin_le_nhds))).exists
    exact alone c (by have := FreeCuts.below_le_upto X t; omega) a
  · obtain ⟨t, a, b, c⟩ := ((Rigid.lt_left hd hφ).and ((FreeCuts.below_left X z.1).and
      (near.filter_mono nhdsWithin_le_nhds))).exists
    exact alone c (by have := FreeCuts.below_le_upto X t; omega) a

/-- **The knots between `k₁` and `k₃`**, with `k₂` between them. -/
theorem list_row (hs : Steps s) {k₁ k₂ k₃ : Knot} (m1 : k₁ ∈ s) (m2 : k₂ ∈ s) (m3 : k₃ ∈ s)
    (h1 : k₁.1 < k₂.1) (h2 : k₂.1 < k₃.1) : ∃ (z : ℕ → Knot) (i N : ℕ), i ≤ N ∧ 0 < N ∧
      z 0 = k₁ ∧ z i = k₂ ∧ z N = k₃ ∧
      (∀ j < N, (z j).1 < (z (j + 1)).1 ∧ (z j).2 ≤ (z (j + 1)).2 ∧
        ∀ y ∈ s, ¬ ((z j).1 < y.1 ∧ y.1 < (z (j + 1)).1)) ∧
      ∀ j, j + 1 < N → ∃ u v, s = u ++ z j :: z (j + 1) :: z (j + 2) :: v := by
  obtain ⟨i₁, l1, e1⟩ := List.mem_iff_getElem.1 m1
  obtain ⟨i₂, l2, e2⟩ := List.mem_iff_getElem.1 m2
  obtain ⟨i₃, l3, e3⟩ := List.mem_iff_getElem.1 m3
  have pw := List.pairwise_iff_getElem.1 (FreeCuts.Notch.chain_iff.1 hs)
  have lt {i j : ℕ} (hi : i < s.length) (hj : j < s.length) (h : s[i].1 < s[j].1) : i < j := by
    by_contra! k
    rcases k.eq_or_lt with rfl | k
    · exact lt_irrefl _ h
    · exact (pw j i hj hi k).1.not_gt h
  have a1 := lt l1 l2 (by rw [e1, e2]; exact h1)
  have a2 := lt l2 l3 (by rw [e2, e3]; exact h2)
  have hz {j : ℕ} (hj : j < s.length) : s.getD j k₁ = s[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  refine ⟨fun j => s.getD (i₁ + j) k₁, i₂ - i₁, i₃ - i₁, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_zero]; rw [hz l1, e1]
  · simp only [show i₁ + (i₂ - i₁) = i₂ by omega]; rw [hz l2, e2]
  · simp only [show i₁ + (i₃ - i₁) = i₃ by omega]; rw [hz l3, e3]
  · intro j hj
    simp only
    rw [hz (show i₁ + j < s.length by omega), hz (show i₁ + (j + 1) < s.length by omega)]
    have k := pw (i₁ + j) (i₁ + (j + 1)) (by omega) (by omega) (by omega)
    refine ⟨k.1, k.2, fun y hy ⟨y1, y2⟩ => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hy
    have := lt _ _ y1
    have := lt _ _ y2
    omega
  · intro j hj
    simp only
    rw [hz (show i₁ + j < s.length by omega), hz (show i₁ + (j + 1) < s.length by omega),
      hz (show i₁ + (j + 2) < s.length by omega)]
    refine ⟨s.take (i₁ + j), s.drop (i₁ + (j + 2) + 1), ?_⟩
    rw [← List.drop_eq_getElem_cons (show i₁ + (j + 2) < s.length by omega),
      show i₁ + (j + 2) = i₁ + (j + 1) + 1 by omega,
      ← List.drop_eq_getElem_cons (show i₁ + (j + 1) < s.length by omega),
      show i₁ + (j + 1) = i₁ + j + 1 by omega,
      ← List.drop_eq_getElem_cons (show i₁ + j < s.length by omega), List.take_append_drop]

end TameBins.Base
