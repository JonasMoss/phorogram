module

public import GridCounts.VisitGeometryClock
import Mathlib.Tactic

/-! # A deterministic pair of roots before seeing the fit

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). A short clock
interval is covered by the root containing its right endpoint and the
preceding root, using the first root twice at the left boundary.
The indices depend only on the interval.
-/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_root_pair {d : ℕ} {p q : ℝ} (_hd : 1 ≤ d) (ha : 0 ≤ p)
    (hb : q ≤ 1) (hab : p ≤ q) (hspan : q-p ≤ width d) :
    ∃ k l, k < 2^d ∧ l < 2^d ∧ ∀ y ∈ Ioc p q,
      y ∈ Ioc (left d k) (right d k) ∨ y ∈ Ioc (left d l) (right d l) := by
  rcases (ha.trans hab).eq_or_lt with he|hq
  · have hz : (0:ℕ) < 2^d := by positivity
    refine ⟨0,0,hz,hz,?_⟩
    intro y hy
    exact ((ha.trans_lt hy.1).not_ge (hy.2.trans he.ge)).elim
  let k := cellOf d q
  have hk : k < 2^d := cellOf_lt hq hb
  have hq' : q ∈ Ioc (left d k) (right d k) := cellOf_mem hq
  refine ⟨k,k-1,hk,(Nat.sub_le _ _).trans_lt hk,?_⟩
  intro y hy
  rcases lt_or_ge (left d k) y with h|h
  · exact Or.inl ⟨h,hy.2.trans hq'.2⟩
  · have hk' : 0 < k := by
      by_contra! h₀
      rw [Nat.eq_zero_of_le_zero h₀,left,Nat.cast_zero,zero_mul] at h
      exact (ha.trans_lt hy.1).not_ge h
    have he : right d (k-1) = left d k := by rw [right,Nat.sub_add_cancel hk']
    have hw := right_sub_left d (k-1)
    rw [he] at hw
    exact Or.inr ⟨by linarith only [hw,hq'.1,hspan,hy.1],h.trans_eq he.symm⟩

theorem knotVisits_le_pair {f : ℝ → ℝ} {x : ℕ → ℝ} {j N d k l : ℕ}
    {a b m T w B₁ B₂ : ℝ} (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t) (ha : 0 ≤ a) (hb : b ≤ 1)
    (ht : 0 < T) (hw : 0 < w) (hwidth : width N ≤ m*w/T)
    (hcover : ∀ y ∈ Ioc (visitClock f a) (visitClock f b),
      y ∈ Ioc (left d k) (right d k) ∨ y ∈ Ioc (left d l) (right d l))
    (h₁ : ((((clockKnots f x j a b).filter fun y =>
      y ∈ Ioc (left d k) (right d k)).image (cellOf N)).card:ℝ) ≤ B₁)
    (h₂ : ((((clockKnots f x j a b).filter fun y =>
      y ∈ Ioc (left d l) (right d l)).image (cellOf N)).card:ℝ) ≤ B₂) :
    (knotVisits x j a b T w : ℝ) ≤ 1 + 2*(B₁+B₂) := by
  let P := clockKnots f x j a b
  let Q (r : ℕ) := (P.filter fun y => y ∈ Ioc (left d r) (right d r)).image (cellOf N)
  have hsub : P.image (cellOf N) ⊆ Q k ∪ Q l := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    rcases hcover _ (clockKnots_in_clock hf hm hl ha hb hy) with hk|hl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,hk⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,hl⟩))
  have hcard : ((P.image (cellOf N)).card:ℝ) ≤ B₁+B₂ := by
    refine le_trans ?_ (add_le_add h₁ h₂)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le (Q k) (Q l))
  have hv := Nat.cast_le (α := ℝ) |>.mpr
    (knotVisits_le_clock (x := x) (j := j) hf hm hl ha hb ht hw hwidth)
  push_cast at hv
  exact hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard (by norm_num)))

end OracleCount.GridCone
