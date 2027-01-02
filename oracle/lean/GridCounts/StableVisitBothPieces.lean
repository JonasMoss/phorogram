module
public import GridCounts.StableVisitLargePieces
import Mathlib.Tactic

/-! # Retaining count differences only on pieces with both paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On a one-sided piece, the signed residual costs at most the number
of surviving vertices. Use the two bounds on those totals separately.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} [Fintype ι] {k : ℕ} {S : VisitScheme k} {U : ι → Set (Fin k)}
    {u D K v T b σ N N' G M η : ℝ} {P R : Finset (Fin k)} {z w : Fin k → ℝ}

def VisitWitness.bothPieces (X : VisitWitness S U u D D K v T z P)
    (Y : VisitWitness S U u D D K v T w R) (b σ M η N : ℝ) : Prop :=
  ∃ Z₀ : Finset ℝ, (Z₀.card:ℝ) < b ∧ X.agree Y Z₀ ∧
    ∀ Z, X.refines Y Z₀ Z → (Z.card:ℝ) ≤ b →
    ∀ g, X.remainder Y Z g →
      N ≤ ∑ s with (X.left.piece Z s).Nonempty ∧ (Y.right.piece Z s).Nonempty ∧
        M < σ*g s ∧ η * visitPieceWeight X.left Y.right Z s < σ*g s, σ*g s

theorem VisitWitness.both_pieces (X : VisitWitness S U u D D K v T z P)
    (Y : VisitWitness S U u D D K v T w R)
    (h : X.largePieces Y b σ M η N) (hσ : |σ| ≤ 1) (hM : 0 ≤ M)
    (hleft : ∀ Z : Finset ℝ, (Z.card:ℝ) ≤ b →
      (∑ s ∈ univ.filter (fun s => Y.right.piece Z s = ∅), ((X.left.piece Z s).card:ℝ)) ≤ G)
    (hright : ∀ Z : Finset ℝ, (Z.card:ℝ) ≤ b →
      (∑ s ∈ univ.filter (fun s => X.left.piece Z s = ∅), ((Y.right.piece Z s).card:ℝ)) ≤ G)
    (he : N' + 2*G ≤ N) : X.bothPieces Y b σ M η N' := by
  obtain ⟨Z₀,h₀,ha,hh⟩ := h
  refine ⟨Z₀,h₀,ha,?_⟩
  intro Z hs hz g hg
  let A (s : ι × VisitRegion Z) := M < σ*g s ∧ η * visitPieceWeight X.left Y.right Z s < σ*g s
  let B (s : ι × VisitRegion Z) :=
    (X.left.piece Z s).Nonempty ∧ (Y.right.piece Z s).Nonempty ∧ A s
  have hc : (∑ s with A s, σ*g s) ≤ (∑ s with B s, σ*g s) +
      ((∑ s with Y.right.piece Z s = ∅, ((X.left.piece Z s).card:ℝ)) +
        ∑ s with X.left.piece Z s = ∅, ((Y.right.piece Z s).card:ℝ)) := by
    simp only [sum_filter,← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    by_cases ht : A s
    · have hu : σ*g s ≤ ((X.left.piece Z s).card:ℝ) + (Y.right.piece Z s).card := by
        rw [← abs_of_nonneg (hM.trans ht.1.le),abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (hg s).abs_le
      rcases (X.left.piece Z s).eq_empty_or_nonempty with hx|hx
      · simpa [B,ht,hx] using hu
      rcases (Y.right.piece Z s).eq_empty_or_nonempty with hy|hy
      · simpa [B,ht,hy] using hu
      simp [B,ht,hx,hy,hx.ne_empty,hy.ne_empty]
    simp only [B,ht,and_false,ite_false,zero_add]
    split_ifs <;> positivity
  have hsum := (he.trans (hh Z hs hz g hg)).trans
    (hc.trans (add_le_add le_rfl (add_le_add (hleft Z hz) (hright Z hz))))
  rw [two_mul] at hsum
  exact le_of_add_le_add_right hsum

end OracleCount.GridCone
