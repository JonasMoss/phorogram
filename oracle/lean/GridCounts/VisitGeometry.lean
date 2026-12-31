module

public import GridCounts.VisitStop
import Mathlib.Tactic

/-! # Visits under two dyadic roots

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Contacts whose
span is at most one root width meet at most two roots, regardless of
their alignment. A bound at any finer scale on each root thus costs
a factor of at most two.
-/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {P : Finset ℝ} {d N : ℕ} {B : ℝ}

theorem visit_roots_card (hp : ∀ y ∈ P, 0 < y)
    (hspan : ∀ x ∈ P, ∀ y ∈ P, y-x ≤ width d) :
    (P.image (cellOf d)).card ≤ 2 := by
  rcases P.eq_empty_or_nonempty with rfl|hP
  · simp
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image P id hP
  let k := cellOf d x
  have hx' : x ∈ Ioc (left d k) (right d k) := cellOf_mem (hp x hx)
  have hsub : P.image (cellOf d) ⊆ {k,k+1} := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    have hy' := cellOf_mem (N := d) (hp y hy)
    have hl := (left_mono d).lt_iff_lt.mp
      (hx'.1.trans_le ((show x ≤ y from hmin y hy).trans hy'.2))
    have hu : y ≤ right d (k+1) := by
      have hs := hspan x hx y hy
      have he := right_sub_left d (k+1)
      rw [right] at hx'
      linarith only [he,hs,hx'.2]
    have hr := (left_mono d).lt_iff_lt.mp (hy'.1.trans_le hu)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem visit_two_roots_mem (hp : ∀ y ∈ P, 0 < y)
    (hspan : ∀ x ∈ P, ∀ y ∈ P, y-x ≤ width d) (hB : 0 ≤ B)
    (h : ∀ k ∈ P.image (cellOf d),
      (((P.filter fun y => y ∈ Ioc (left d k) (right d k)).image (cellOf N)).card:ℝ) ≤ B) :
    ((P.image (cellOf N)).card:ℝ) ≤ 2*B := by
  let R := P.image (cellOf d)
  let A (k : ℕ) := (P.filter fun y => y ∈ Ioc (left d k) (right d k)).image (cellOf N)
  have hsub : P.image (cellOf N) ⊆ R.biUnion A := by
    intro j hj
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_biUnion.mpr ⟨cellOf d y,Finset.mem_image_of_mem _ hy,
      Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,cellOf_mem (hp y hy)⟩,rfl⟩⟩
  calc
    _ ≤ ∑ k ∈ R, ((A k).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ R, B := Finset.sum_le_sum h
    _ ≤ 2*B := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast visit_roots_card hp hspan) hB

theorem visit_two_roots (hp : ∀ y ∈ P, y ∈ Ioc (0:ℝ) 1)
    (hspan : ∀ x ∈ P, ∀ y ∈ P, y-x ≤ width d) (hB : 0 ≤ B)
    (h : ∀ k < 2^d,
      (((P.filter fun y => y ∈ Ioc (left d k) (right d k)).image (cellOf N)).card:ℝ) ≤ B) :
    ((P.image (cellOf N)).card:ℝ) ≤ 2*B := by
  refine visit_two_roots_mem (fun y hy => (hp y hy).1) hspan hB ?_
  intro k hk
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
  exact h _ (cellOf_lt (hp y hy).1 (hp y hy).2)

end OracleCount.GridCone
