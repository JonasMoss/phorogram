module
public import GridCounts.StableVisitLayout
import Mathlib.Tactic

/-! # Consecutive starts in a common anchor overlap

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Increasing knot times stay in the same block and in both open
intervals between any two starts in the overlap.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def visitInner {k : ℕ} (A : VisitLayout k) (u : ℝ) (x : ℕ → ℝ) (j : ℕ)
    (i : ↥A.blocks) :=
  (range j).filter fun n => visitBlock A.b A.N A.r (x n) = i.val ∧ x n ∈ A.overlap u i

theorem Route.visit_inner_interval {k j : ℕ} {A : VisitLayout k} {u L : ℝ}
    {S : Set ℝ} {x : ℕ → ℝ} (hx : Route S 0 L x j) (hb : 0 < A.b)
    (i : ↥A.blocks) (hne : (visitInner A u x j i).Nonempty) :
    ∃ a c, a ≤ c ∧ c < j ∧ visitInner A u x j i = Finset.Icc a c := by
  let T := visitInner A u x j i
  let a := T.min' hne
  let c := T.max' hne
  have ha : a ∈ T := min'_mem _ _
  have hc : c ∈ T := max'_mem _ _
  have hac : a ≤ c := le_max' _ _ ha
  obtain ⟨_,ha',ha₁,ha₂⟩ := mem_filter.mp ha
  obtain ⟨hj,hc',hc₁,hc₂⟩ := mem_filter.mp hc
  have hcj := mem_range.mp hj
  refine ⟨a,c,hac,hcj,Subset.antisymm (fun n hn =>
    mem_Icc.mpr ⟨min'_le T n hn,le_max' T n hn⟩) ?_⟩
  intro n hn
  obtain ⟨hl,hr⟩ := mem_Icc.mp hn
  have h₁ := hx.mono.monotoneOn (hac.trans hcj.le) (hr.trans hcj.le) hl
  have h₂ := hx.mono.monotoneOn (hr.trans hcj.le) hcj.le hr
  refine mem_filter.mpr ⟨mem_range.mpr (hr.trans_lt hcj),?_,
    ⟨ha₁.1.trans_le h₁,h₂.trans_lt hc₁.2⟩,⟨ha₂.1.trans_le h₁,h₂.trans_lt hc₂.2⟩⟩
  rcases hac.eq_or_lt with he|he
  · rw [show n = a by omega,ha']
  exact hx.visit_inside hb ⟨he,hcj,ha',hc'⟩ hl hr

theorem visitInner_disjoint {k : ℕ} (A : VisitLayout k) (u : ℝ) (x : ℕ → ℝ) (j : ℕ) :
    Pairwise (fun i l : ↥A.blocks => Disjoint (visitInner A u x j i) (visitInner A u x j l)) := by
  intro i l hil
  exact disjoint_left.mpr fun _ hi hl => hil (Subtype.ext
    ((mem_filter.mp hi).2.1.symm.trans (mem_filter.mp hl).2.1))

end OracleCount.GridCone
