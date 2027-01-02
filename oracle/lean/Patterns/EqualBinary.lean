module
public import Patterns.EqualPieces
public import Patterns.Empirical
public import Halving.Gain
import Mathlib.Tactic

/-! # The two descriptions of halving give the same empirical risk

See oracle/notes/split-patterns.md, §4, Corollary 5b. A node of an
ordered equal two-piece tree is exactly a permitted midpoint cut.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory Set HaarRisk Template

private abbrev twoPieces := pieces 2 (by decide)

private theorem midpoint (l r : ℝ) : twoPieces.knot l r 1 = l + 1/2*(r-l) := by
  have h := twoPieces.knot_diff (l := l) (r := r) ⟨0,by decide⟩
  rw [Pattern.knot_zero] at h
  have hp : twoPieces.p ⟨0,by decide⟩ = 1/2 := by
    change 1 / ((2:ℕ):ℝ) = 1/2
    norm_num
  rw [hp] at h
  exact sub_eq_iff_eq_add'.mp h

private theorem pair_bins (l r : ℝ) (U V : PTree (base twoPieces)) :
    (PTree.node (S := base twoPieces) () (fun i => if i.val = 0 then U else V)).bins l r =
      U.bins l (l + 1/2*(r-l)) ∪ V.bins (l + 1/2*(r-l)) r := by
  have ht : twoPieces.knot l r 2 = r := twoPieces.knot_top
  rw [PTree.bins]
  ext e
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
  simp only [base]
  constructor
  · rintro ⟨i,hi⟩
    change Fin 2 at i
    fin_cases i
    · left
      simpa [Pattern.knot_zero,midpoint] using hi
    · right
      simpa [midpoint,ht] using hi
  · rintro (he|he)
    · refine ⟨⟨0,by decide⟩,?_⟩
      simpa [Pattern.knot_zero,midpoint] using he
    · refine ⟨⟨1,by decide⟩,?_⟩
      simpa [midpoint,ht] using he

private theorem to_pair (T : HaarRisk.Tree) {l r : ℝ}
    (ha : T.Allowed (fractionCuts Halving.half) l r) :
    ∃ U : PTree (base twoPieces), U.bins l r = T.bins l r := by
  induction T generalizing l r with
  | leaf => exact ⟨.leaf,rfl⟩
  | split t L R ih jh =>
    rw [HaarRisk.Tree.Allowed] at ha
    obtain ⟨U,hU⟩ := ih ha.2.1
    obtain ⟨V,hV⟩ := jh ha.2.2
    have ht : t = l + 1/2*(r-l) := by simpa [fractionCuts,Halving.half] using ha.1
    subst t
    exact ⟨_,(pair_bins l r U V).trans (by rw [HaarRisk.Tree.bins,hU,hV])⟩

/-- Equality holds on each sample, even before taking the expectation. -/
theorem loss_two (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) :
    patternLoss (base (pieces 2 (by decide))) f X =
      dictLoss f X (fractionCuts Halving.half) 0 := by
  unfold patternLoss dictLoss iInf
  congr 1
  ext z
  constructor
  · rintro ⟨U,rfl⟩
    obtain ⟨T,hv,hb,_,ha⟩ := U.embed_in zero_lt_one
    have ht : T.Allowed (fractionCuts Halving.half) 0 1 := by
      apply ha
      intro i l r _ j hj
      change j + 1 < 2 at hj
      have : j = 0 := by omega
      subst j
      change twoPieces.knot l r 1 ∈ fractionCuts Halving.half l (twoPieces.knot l r 2)
      rw [midpoint,show twoPieces.knot l r 2 = r from twoPieces.knot_top]
      simp [fractionCuts,Halving.half]
    exact ⟨⟨T,hv,ht⟩,by dsimp only; rw [hb]⟩
  · rintro ⟨⟨T,_,ha⟩,rfl⟩
    obtain ⟨U,hU⟩ := to_pair T ha
    exact ⟨U,by dsimp only; rw [hU]⟩

theorem risk_two (f : ℝ → ℝ) :
    patternRisk (base (pieces 2 (by decide))) f = empiricalRisk Halving.half f := by
  funext n
  simp only [patternRisk,empiricalRisk,loss_two]

#print axioms risk_two

end OracleCount.Patterns.Equal
