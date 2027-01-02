module
public import GridCounts.VisitBlock
public import GridCounts.VisitGeometry
import Mathlib.Tactic

/-! # An adaptive block for a short run

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). A run whose
clock span is at most the width at depth j meets at most two nodes
there. Apply their bounds at relative depth J-j. The same random
factor can be used for all choices of the run.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def VisitSpan (w : Batch) (d k J : ℕ) (U : ℝ) : Prop :=
  ∀ j ≤ J, ∀ (P : Finset ℝ) (v : ℝ → ℝ) (E : ℝ), HasEnergyOn v 0 1 E →
    (∀ y ∈ P, y ∈ Ioc (left d k) (right d k)) → (∀ y ∈ P, VisitContact w v y) →
    (∀ x ∈ P, ∀ y ∈ P, y-x ≤ width (d+j)) →
      ((P.image (cellOf (d+J))).card:ℝ) ≤
        2*((1+E)*((4/3:ℝ)^j*U)*√((2:ℝ)^(J-j)))

theorem visit_subblocks :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d k J : ℕ) (T : ℝ), 0 < T → (n:ℝ) = T^3 →
      1 ≤ d → k < 2^d → 1 ≤ (n:ℝ)*width (d+J) →
      ∃ U : (Fin n → ℝ) → ℝ, Measurable U ∧ (∀ X, 0 ≤ U X) ∧
        Integrable (fun X => U X ^ 4) (iidLaw linearLaw n) ∧
        (∫ X, U X ^ 4 ∂iidLaw linearLaw n) ≤ A ∧
        ∀ᵐ X ∂iidLaw linearLaw n, VisitSpan (sampleTimes n X) d k J (U X) := by
  obtain ⟨A,hA,hb⟩ := visit_block
  refine ⟨3*A,by positivity,?_⟩
  intro n d k J T ht hn hd hk hm
  have hex (j i : ℕ) : ∃ K : (Fin n → ℝ) → ℝ, j ≤ J → i ∈ descendants k j →
      Measurable K ∧ (∀ x, 0 ≤ K x) ∧ Integrable (fun x => K x ^ 4) (iidLaw linearLaw n) ∧
      (∫ x, K x ^ 4 ∂iidLaw linearLaw n) ≤ A ∧
      ∀ᵐ x ∂iidLaw linearLaw n, BlockVisits (sampleTimes n x) (d+j) i (J-j) (K x) := by
    by_cases h : j ≤ J ∧ i ∈ descendants k j
    · obtain ⟨K,hK⟩ := hb n (d+j) i (J-j) T ht hn (by omega)
        (descendant_lt hk h.2) (by rw [show d+j+(J-j) = d+J by omega]; exact hm)
      exact ⟨K,fun _ _ => hK⟩
    · exact ⟨fun _ => 0,fun hj hi => (h ⟨hj,hi⟩).elim⟩
  choose K hK using hex
  obtain ⟨U,hu,h₀,hi,h4,hbound⟩ := visit_fourth (m := J) (descendants k) K hA
    (fun j _ => (descendants_card k j).le) (fun j hj i h => (hK j i hj h).1)
    (fun j hj i h => (hK j i hj h).2.2.1) (fun j hj i h => (hK j i hj h).2.2.2.1)
  refine ⟨U,hu,h₀,hi,h4,?_⟩
  have hae : ∀ᵐ X ∂iidLaw linearLaw n, ∀ j ≤ J, ∀ i ∈ descendants k j,
      BlockVisits (sampleTimes n X) (d+j) i (J-j) (K j i X) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun h => (hK j i hj h).2.2.2.2
  filter_upwards [hae] with X hx
  intro j hj P v E hv hp hh hs
  have hE := hv.nonneg
  have hU := h₀ X
  have hpos (y) (hy : y ∈ P) := (left_nonneg _ _).trans_lt (hp y hy).1
  refine visit_two_roots_mem hpos hs (by positivity) ?_
  intro i hi
  have hdesc : i ∈ descendants k j := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    rw [mem_descendants,cellOf_div (by omega) (hpos y hy),Nat.add_sub_cancel,cellOf_eq (hp y hy)]
  have hc := hx j hj i hdesc (P.filter fun y => y ∈ Ioc (left (d+j) i) (right (d+j) i))
    v E hv (fun _ h => (Finset.mem_filter.mp h).2) (fun y h => hh y (Finset.mem_filter.mp h).1)
  rw [show d+j+(J-j) = d+J by omega] at hc
  refine hc.trans ?_
  gcongr
  exact hbound j hj i hdesc X

end OracleCount.GridCone
