module
public import Penalised.FastSlopeSumRuns
import Mathlib.Tactic

/-! Counting anchors inside even blocks. See oracle/notes/response-profile.md,
Count tests and the all-long comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumRunHalf
open ShapeReplace
open scoped Classical

variable {D : Bins} {a b t : ℝ} {m : ℕ}

/-- Every small start is the right endpoint of an anchor or the left
endpoint of the whole block. The starts are distinct. -/
theorem count (hD : Piece a b D)
    (ha : ∀ x y z, (x,y) ∈ D → (y,z) ∈ D → y-x < t → z-y < t → False) :
    D.card ≤ 2*(D.filter fun e => t ≤ e.2-e.1).card+1 := by
  let P := fun e : ℝ × ℝ => t ≤ e.2-e.1
  let A := D.filter P
  let S := D.filter fun e => ¬P e
  have hS : S.card ≤ (insert a (A.image Prod.snd)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro e he
      obtain ⟨he,hs⟩ := Finset.mem_filter.mp he
      rcases (hD.proper e he).1.eq_or_lt with h|h
      · exact Finset.mem_insert.mpr (.inl h.symm)
      obtain ⟨u,hu⟩ := SlopeSumRuns.before hD (show (e.1,e.2) ∈ D from he) h
      have hl : t ≤ e.1-u := le_of_not_gt fun hv => ha u _ _ hu he hv (lt_of_not_ge hs)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(u,e.1),Finset.mem_filter.mpr ⟨hu,hl⟩,rfl⟩)
    intro e he d hd heq
    have he' : e ∈ D := (Finset.mem_filter.mp he).1
    have hd' : d ∈ D := (Finset.mem_filter.mp hd).1
    rcases hD.sep _ he' _ hd' with h|h|h
    · exact h
    · exact ((hD.proper e he').2.1.not_ge (h.trans_eq heq.symm)).elim
    exact ((hD.proper d hd').2.1.not_ge (h.trans_eq heq)).elim
  have hu : S.card ≤ A.card+1 :=
    hS.trans ((Finset.card_insert_le ..).trans (Nat.succ_le_succ Finset.card_image_le))
  have ht : A.card + S.card = D.card := Finset.card_filter_add_card_filter_not (s := D) P
  change D.card ≤ 2*A.card+1
  omega

theorem half (hD : Piece a b D)
    (ha : ∀ x y z, (x,y) ∈ D → (y,z) ∈ D → y-x < t → z-y < t → False)
    (hcard : D.card = 2*m) : m ≤ (D.filter fun e => t ≤ e.2-e.1).card := by
  have := count hD ha
  omega

end OracleCount.Penalised.Extreme.Fast.SlopeSumRunHalf
