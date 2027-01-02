module
public import Penalised.FastScore
public import Count.BufferPatch
import Mathlib.Tactic

/-! Replace an entire contiguous family of bins. The old and new patches
may share bins, and neither needs to be enumerated in endpoint order.
The price and all other additive scores change only on this family. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeReplace
open Set

abbrev Piece (l r : ℝ) (D : Bins) := Patch (fun _ => True) l r D

def Feasible (w l r : ℝ) (D : Bins) : Prop :=
  Piece l r D ∧ ∀ e ∈ D, w ≤ e.2 - e.1

variable {B D E : Bins} {w l r x δ α price : ℝ} {n : ℕ} {X : Fin n → ℝ}

theorem Feasible.singleton (hw : 0 < w) (h : w ≤ r-l) : Feasible w l r {(l,r)} :=
  ⟨Patch.singleton (sub_pos.mp (hw.trans_le h)) trivial trivial,
    fun e he => by obtain rfl := Finset.mem_singleton.mp he; exact h⟩

theorem Feasible.append (hd : Feasible w l x D) (he : Feasible w x r E)
    (hl : l ≤ x) (hr : x ≤ r) : Feasible w l r (D ∪ E) :=
  ⟨hd.1.append he.1 hl hr, fun e h => (Finset.mem_union.mp h).elim (hd.2 e) (he.2 e)⟩

theorem inside (hB : Valid w B) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hk : IsKnot B l) (hk' : IsKnot B r) : Feasible w l r (insideBins B l r) :=
  ⟨hB.1.inside_patch hl hr hk hk', fun e he => hB.2 e (Finset.mem_filter.mp he).1⟩

/-- Each untouched bin lies entirely to one side of the patch. -/
theorem outside (hB : Valid w B) (hsub : D ⊆ B) (hD : Piece l r D)
    {e : ℝ × ℝ} (he : e ∈ B \ D) (hlt : l < r) :
    e.2 ≤ l ∨ r ≤ e.1 := by
  obtain ⟨heB,hne⟩ := Finset.mem_sdiff.mp he
  by_cases hr : r ≤ e.1
  · exact Or.inr hr
  left
  by_contra! hl
  obtain ⟨d,hd,ht⟩ := hD.covers (max l e.1)
    ⟨le_max_left ..,max_lt hlt (not_le.mp hr)⟩
  have hh := max_lt hl (hB.1.proper e heB).2.1
  rcases hB.1.sep e heB d (hsub hd) with rfl|ha|hb
  · exact hne hd
  · exact hh.not_ge (ha.trans ht.1)
  · exact ht.2.not_ge (hb.trans (le_max_right ..))

private theorem cross (hB : Valid w B) (hsub : D ⊆ B) (hD : Piece l r D)
    (hE : Piece l r E) {e f : ℝ × ℝ} (he : e ∈ B \ D) (hf : f ∈ E) :
    e.2 ≤ f.1 ∨ f.2 ≤ e.1 := by
  obtain ⟨h₁,h₂,h₃⟩ := hE.proper _ hf
  exact (outside hB hsub hD he (h₁.trans_lt (h₂.trans_le h₃))).imp
    (fun h => h.trans h₁) h₃.trans

theorem replacement_disjoint (hB : Valid w B) (hsub : D ⊆ B) (hD : Piece l r D)
    (hE : Piece l r E) : Disjoint (B \ D) E := by
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  exact (hE.proper e hf).2.1.not_ge ((cross hB hsub hD hE he hf).elim id id)

private theorem unit_interval (hB : Valid w B) (hsub : D ⊆ B) (hD : Piece l r D)
    {t : ℝ} (ht : t ∈ Ico l r) : t ∈ Ico (0:ℝ) 1 := by
  obtain ⟨e,he,ht'⟩ := hD.covers t ht
  have hv := hB.1.proper e (hsub he)
  exact ⟨hv.1.trans ht'.1, ht'.2.trans_le hv.2.2⟩

theorem replace_valid (hB : Valid w B) (hsub : D ⊆ B) (hD : Piece l r D)
    (hE : Feasible w l r E) : Valid w ((B \ D) ∪ E) := by
  have hs : B \ D ⊆ B := Finset.sdiff_subset
  refine ⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact hB.1.proper _ (hs h)
    obtain ⟨h₁,h₂,h₃⟩ := hE.1.proper _ h
    have h₀ := unit_interval hB hsub hD (show e.1 ∈ Ico l r from ⟨h₁,h₂.trans_le h₃⟩)
    refine ⟨h₀.1,h₂,?_⟩
    by_contra! ht
    exact (unit_interval hB hsub hD (show (1:ℝ) ∈ Ico l r from
      ⟨h₁.trans h₀.2.le,ht.trans_le h₃⟩)).2.false
  · intro e he f hf
    rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hf with hf|hf
    · exact hB.1.sep e (hs he) f (hs hf)
    · exact Or.inr (cross hB hsub hD hE.1 he hf)
    · exact Or.inr (cross hB hsub hD hE.1 hf he).symm
    · exact hE.1.sep e he f hf
  · intro t ht
    by_cases h : t ∈ Ico l r
    · obtain ⟨e,he,het⟩ := hE.1.covers t h
      exact ⟨e,Finset.mem_union_right _ he,het⟩
    obtain ⟨e,he,het⟩ := hB.1.covers t ht
    refine ⟨e,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,?_⟩),het⟩
    intro hd
    obtain ⟨h₁,_,h₂⟩ := hD.proper e hd
    exact h ⟨h₁.trans het.1,het.2.trans_le h₂⟩
  · intro e he
    exact (Finset.mem_union.mp he).elim (fun h => hB.2 e (hs h)) (hE.2 e)


/-- Cancellation for an arbitrary per-bin weight, with no sign conditions. -/
theorem sum_change (hB : Valid w B) (hsub : D ⊆ B) (hD : Piece l r D)
    (hE : Piece l r E) (g : ℝ × ℝ → ℝ) :
    (∑ e ∈ (B \ D) ∪ E, g e) - (∑ e ∈ B, g e) = (∑ e ∈ E, g e) - ∑ e ∈ D, g e := by
  rw [Finset.sum_union (replacement_disjoint hB hsub hD hE)]
  linarith only [Finset.sum_sdiff hsub (f := g)]

theorem criterion_sum (α price : ℝ) (X : Fin n → ℝ) (B : Bins) :
    criterion α price X B = ∑ e ∈ B, criterion α price X {e} := by
  simp only [criterion,penalty,Finset.sum_singleton,Finset.mul_sum,Finset.sum_sub_distrib]

theorem criterion_append (hD : Piece l x D) (hE : Piece x r E)
    (α price : ℝ) (X : Fin n → ℝ) :
    criterion α price X (D ∪ E) = criterion α price X D + criterion α price X E := by
  rw [criterion_sum _ _ _ (D ∪ E),Finset.sum_union (hD.disjoint hE),
    ← criterion_sum,← criterion_sum]

theorem criterion_change (hB : Valid w B) (hsub : D ⊆ B) (hD : Piece l r D)
    (hE : Piece l r E) (α price : ℝ) (X : Fin n → ℝ) :
    criterion α price X ((B \ D) ∪ E) - criterion α price X B =
      criterion α price X E - criterion α price X D := by
  simpa only [← criterion_sum] using
    sum_change hB hsub hD hE (fun e => criterion α price X {e})

theorem local_sum_bound {g : ℝ × ℝ → ℝ}
    (hfit : NearMax w δ (fun C => ∑ e ∈ C, g e) B)
    (hsub : D ⊆ B) (hD : Piece l r D) (hE : Feasible w l r E) :
    (∑ e ∈ E, g e) ≤ (∑ e ∈ D, g e) + δ := by
  have h := hfit.bound _ (replace_valid hfit.valid hsub hD hE)
  linarith only [h, sum_change hfit.valid hsub hD hE.1 g]

/-- A single global tolerance applies to any one local competitor,
including an exterior held fixed and an arbitrary number of new bins. -/
theorem local_bound (hfit : NearMax w δ (criterion α price X) B)
    (hsub : D ⊆ B) (hD : Piece l r D) (hE : Feasible w l r E) :
    criterion α price X E ≤ criterion α price X D + δ := by
  have h := hfit.bound _ (replace_valid hfit.valid hsub hD hE)
  linarith only [h,criterion_change hfit.valid hsub hD hE.1 α price X]

theorem one_unit (hfit : NearMax w 1 (criterion α price X) B)
    (hsub : D ⊆ B) (hD : Piece l r D) (hE : Feasible w l r E) :
    criterion α price X E ≤ criterion α price X D + 1 :=
  local_bound hfit hsub hD hE

theorem at_knots (hfit : NearMax w δ (criterion α price X) B)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hk : IsKnot B l) (hk' : IsKnot B r)
    (hE : Feasible w l r E) :
    criterion α price X E ≤ criterion α price X (insideBins B l r) + δ :=
  local_bound hfit (Finset.filter_subset _ _) (inside hfit.valid hl hr hk hk').1 hE

theorem split_four {a b c : ℝ} (hfit : NearMax w δ (criterion α price X) B)
    (he : (l,r) ∈ B) (hw : 0 < w)
    (h₁ : w ≤ a-l) (h₂ : w ≤ b-a) (h₃ : w ≤ c-b) (h₄ : w ≤ r-c) :
    criterion α price X {(l,a)} + criterion α price X {(a,b)} +
      criterion α price X {(b,c)} + criterion α price X {(c,r)} ≤
        criterion α price X {(l,r)} + δ := by
  have p := Feasible.singleton hw h₁
  have q := Feasible.singleton hw h₂
  have s := Feasible.singleton hw h₃
  have t := Feasible.singleton hw h₄
  have pq := p.append q (by linarith) (by linarith)
  have pqs := pq.append s (by linarith) (by linarith)
  have pqst := pqs.append t (by linarith) (by linarith)
  have hD : Piece l r {(l,r)} := Patch.singleton (hfit.valid.1.proper _ he).2.1 trivial trivial
  have h := local_bound hfit (Finset.singleton_subset_iff.mpr he) hD pqst
  rwa [criterion_append pqs.1 t.1,criterion_append pq.1 s.1,criterion_append p.1 q.1] at h

end OracleCount.Penalised.Extreme.Fast.ShapeReplace
