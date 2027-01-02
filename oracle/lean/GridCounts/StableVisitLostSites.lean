module
public import GridCounts.StableVisitTrimSum
import Mathlib.Tactic

/-! # Disjoint sections touching a lost site

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each affected section pays for itself with one lost knot. Along a
route the knots have distinct locations, including the two endpoints.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_lost_sites {ι : Type} [Fintype ι] {a b : ι → ℕ} {x : ℕ → ℝ}
    {S : Set ℝ} {L U : ℝ} {j : ℕ} (hx : Route S L U x j) (hb : ∀ i, b i ≤ j)
    (hd : Pairwise (fun i k => Disjoint (Icc (a i) (b i)) (Icc (a k) (b k))))
    (Z : Finset ℝ) :
    (univ.filter (fun i => ∃ n, a i ≤ n ∧ n ≤ b i ∧ x n ∈ Z)).card ≤ Z.card := by
  let P (i : ι) (n : ℕ) := a i ≤ n ∧ n ≤ b i ∧ x n ∈ Z
  let n (i : ι) := Classical.epsilon (P i)
  have hn (i : ι) (hi : i ∈ univ.filter (fun k => ∃ t, P k t)) : P i (n i) :=
    Classical.epsilon_spec (mem_filter.mp hi).2
  refine card_le_card_of_injOn (fun i => x (n i)) (fun i hi => (hn i hi).2.2) ?_
  intro i hi k hk he
  obtain ⟨hli,hri,_⟩ := hn i hi
  obtain ⟨hlk,hrk,_⟩ := hn k hk
  have heq := hx.mono.injOn (hri.trans (hb i)) (hrk.trans (hb k)) he
  by_contra h
  exact disjoint_left.mp (hd h) (mem_Icc.mpr ⟨hli,hri⟩) (heq.symm ▸ mem_Icc.mpr ⟨hlk,hrk⟩)

end OracleCount.GridCone
