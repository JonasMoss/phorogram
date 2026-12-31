module
public import GridCounts.StableVisitLayoutFit
public import GridCounts.StableVisitLayoutSpan
public import GridCounts.StableVisitLayoutMarks
public import GridCounts.StableVisitLayoutCode
import Mathlib.Tactic

/-! # All interior knots lie in the selected strips

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only the outer endpoints are protected. Each interior knot is a marked
positive lattice time and obeys the tube bound from its own chord.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k j m : ℕ} {A : VisitLayout k} {u D K J H κ v L : ℝ} {x y : ℕ → ℝ}
    {p : Path × Path} {a c : ℕ → Fin k}

def VisitLayout.clear (A : VisitLayout k) (u : ℝ) : Prop :=
  ∀ i ∈ A.blocks, ∀ n, A.index u n = i → visitTime u n ∈ A.overlap u i → n ∉ A.guard

theorem VisitLayout.of_guards_clear [NeZero k] {b : ℝ} {N r : ℕ}
    {I : Finset ℕ} {X Y : Finset (Fin k)}
    (hX : ∀ i ∈ I, (visitBlockGuard u b N r X i).Nonempty)
    (hY : ∀ i ∈ I, (visitBlockGuard u b N r Y i).Nonempty)
    (hp : ∀ i ∈ I, ∃ a c d e, visitBlockGuard u b N r X i = {a,c} ∧
      visitBlockGuard u b N r Y i = {d,e} ∧ a < c ∧ d < e) :
    (of_guards u b N r I X Y hX hY).clear u := by
  intro i hi n hn ho
  obtain ⟨a,c,d,e,hx,hy,ha,hd⟩ := hp i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := of_guards_pair hX hY hi hx hy ha hd
  rw [overlap,h₁,h₂,h₃,h₄] at ho
  exact (of_guards_group hX hY hi hx hy ha hd hn ho).1

theorem VisitLayout.clear.group (hc : A.clear u) {i : ↥A.blocks} {n : Fin k}
    (hn : A.index u n = i.val) (ho : visitTime u n ∈ A.overlap u i) :
    n ∈ A.group u i :=
  ⟨⟨hn.symm ▸ i.property,hc _ i.property n hn ho,by rwa [hn]⟩,hn⟩

theorem VisitLayout.inner_hit
    (hu : 0 < u) (hb : 0 < A.b) (hN : 0 < A.N) (hD : A.N*A.b ≤ D)
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id v) x j)
    (hc : A.clear u) (hs : A.spans u a c x j)
    (ha : ∀ i, A.overlap u i ⊆ Set.Ioo (visitTime u (a i)) (visitTime u (c i)))
    (hv : K*|v| ≤ D^3) (hk : ∀ i ∈ A.blocks, visitLoad A.b A.N A.r x j i ≤ K)
    {P : Finset (Fin k)} (hm : visitRouteMarks u x j ⊆ P)
    {i : ↥A.blocks} {n : ℕ} (hn : n ∈ visitInner A u x j i) :
    ∃ l ∈ P, l ∈ A.group u i ∧ x n = u*(l.val+1:ℕ) ∧
      |visitHeights (lineSteps k 0 u p) l -
        A.center u a c (visitHeights (lineSteps k 0 u p)) l| ≤ 2*D^2 := by
  obtain ⟨hn,hn',ho⟩ := mem_filter.mp hn
  have hj := (mem_range.mp hn).le
  obtain ⟨s,t,ht,hl,hr⟩ := hs i i.property
  have hsj := ht.1.le.trans ht.2.1.le
  have hsn := (hx.mono.lt_iff_lt hsj hj).mp (hl.trans_lt (ha _ ho).1)
  have hnt := (hx.mono.lt_iff_lt hj ht.2.1.le).mp ((ha _ ho).2.trans_eq hr.symm)
  obtain ⟨l,hP,he⟩ := (hx.visit_marks hu).2 n hj ((Nat.zero_le _).trans_lt hsn)
  have hg : l ∈ A.group u i := hc.group (by rw [index,← he]; exact hn') (he ▸ ho)
  obtain ⟨h₁,h₂⟩ := hx.visit_span hb hN ht
  refine ⟨l,hm hP,hg,he,?_⟩
  rw [center_group hg]
  exact ox.visit_anchor_hit ht.1 ht.2.1.le hsn.le hnt.le (h₁.trans hD)
    ((mul_le_mul_of_nonneg_right (h₂.trans (hk i i.property)) (abs_nonneg _)).trans hv)
    hl hr he

end OracleCount.GridCone
