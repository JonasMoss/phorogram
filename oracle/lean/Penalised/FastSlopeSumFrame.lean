module
public import Penalised.FastSlopeSumTheorem
import Mathlib.Tactic

/-! Gluing whole families of disjoint replacements. An exterior is a partial partition with exactly the specified open slots. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumFrame
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}
variable {P Q : ℝ → Bins} {z : ℝ}

structure Frame (w : ℝ) (G : Finset ℝ) (t : ℝ) (B : Bins) : Prop where
  strip : ∀ x ∈ G, 0 ≤ x ∧ x+t ≤ 1
  proper : ∀ e ∈ B, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1
  wide : ∀ e ∈ B, w ≤ e.2-e.1
  sep : ∀ e ∈ B, ∀ d ∈ B, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1
  outside : ∀ e ∈ B, ∀ x ∈ G, e.2 ≤ x ∨ x+t ≤ e.1
  covers : ∀ y ∈ Ico (0:ℝ) 1, (∀ x ∈ G, y ∉ Ico x (x+t)) → ∃ e ∈ B, y ∈ Ico e.1 e.2

def glue (B : Bins) (G : Finset ℝ) (P : ℝ → Bins) := B ∪ G.biUnion P

theorem separate_bins (hs : Separate G t) (hP : ∀ x ∈ G, Piece x (x+t) (P x))
    {x y : ℝ} (hx : x ∈ G) (hy : y ∈ G) (hne : x ≠ y)
    {e d : Bin} (he : e ∈ P x) (hd : d ∈ P y) :
    e.2 ≤ d.1 ∨ d.2 ≤ e.1 := by
  obtain ⟨hl,_,hr⟩ := (hP x hx).proper e he
  obtain ⟨hl',_,hr'⟩ := (hP y hy).proper d hd
  exact (hs x hx y hy hne).imp (fun h => hr.trans (h.trans hl')) (fun h => hr'.trans (h.trans hl))

theorem pairwise (hs : Separate G t) (hP : ∀ x ∈ G, Piece x (x+t) (P x)) :
    (G : Set ℝ).PairwiseDisjoint P := by
  intro x hx y hy hne
  exact Finset.disjoint_left.mpr fun e he hd =>
    ((hP x hx).proper _ he).2.1.not_ge ((separate_bins hs hP hx hy hne he hd).elim id id)

theorem cross (hB : Frame w G t B) (hP : ∀ x ∈ G, Piece x (x+t) (P x))
    {e d : Bin} (he : e ∈ B) (hd : d ∈ G.biUnion P) :
    e.2 ≤ d.1 ∨ d.2 ≤ e.1 := by
  obtain ⟨x,hx,hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hl,_,hr⟩ := (hP x hx).proper d hd
  exact (hB.outside _ he x hx).imp (fun h => h.trans hl) hr.trans

theorem disjoint (hB : Frame w G t B) (hP : ∀ x ∈ G, Piece x (x+t) (P x)) :
    Disjoint B (G.biUnion P) :=
  Finset.disjoint_left.mpr fun _ he hd =>
    (hB.proper _ he).2.1.not_ge ((cross hB hP he hd).elim id id)

theorem valid (hB : Frame w G t B) (hs : Separate G t)
    (hP : ∀ x ∈ G, Feasible w x (x+t) (P x)) : Valid w (glue B G P) := by
  have hp := fun x hx => (hP x hx).1
  refine ⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact hB.proper e h
    obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hl,hm,hr⟩ := (hp x hx).proper e he
    exact ⟨(hB.strip x hx).1.trans hl,hm,hr.trans (hB.strip x hx).2⟩
  · intro e he d hd
    rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hd with hd|hd
    · exact hB.sep e he d hd
    · exact Or.inr (cross hB hp he hd)
    · exact Or.inr (cross hB hp hd he).symm
    obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨y,hy,hd⟩ := Finset.mem_biUnion.mp hd
    by_cases h : x = y
    · subst y; exact (hp x hx).sep e he d hd
    exact Or.inr (separate_bins hs hp hx hy h he hd)
  · intro y hy
    by_cases ht : ∀ x ∈ G, y ∉ Ico x (x+t)
    · obtain ⟨e,he,h⟩ := hB.covers _ hy ht
      exact ⟨e,Finset.mem_union_left _ he,h⟩
    push Not at ht
    obtain ⟨x,hx,hx'⟩ := ht
    obtain ⟨e,he,h⟩ := (hp x hx).covers _ hx'
    exact ⟨e,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,he⟩),h⟩
  intro e he
  rcases Finset.mem_union.mp he with h|h
  · exact hB.wide e h
  obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp h
  exact (hP x hx).2 _ he


theorem extract (hB : Valid w B) (ht : 0 < t) (hP : ∀ x ∈ G, Piece x (x+t) (P x))
    (hs : ∀ x ∈ G, P x ⊆ B) : Frame w G t (B \ G.biUnion P) := by
  have hsub : B \ G.biUnion P ⊆ B := Finset.sdiff_subset
  refine ⟨?_,fun e he => hB.1.proper e (hsub he),fun e he => hB.2 e (hsub he),
    fun e he d hd => hB.1.sep e (hsub he) d (hsub hd),?_,?_⟩
  · intro x hx
    obtain ⟨e,he,hy⟩ := (hP x hx).covers x ⟨le_rfl,lt_add_of_pos_right _ ht⟩
    have hl := (hB.1.proper e (hs x hx he)).1.trans hy.1
    refine ⟨hl,?_⟩
    by_contra! hu
    obtain ⟨d,hd,hz⟩ := (hP x hx).covers 1 ⟨(hy.2.trans_le (hB.1.proper e (hs x hx he)).2.2).le,hu⟩
    exact hz.2.not_ge (hB.1.proper d (hs x hx hd)).2.2
  · intro e he x hx
    obtain ⟨he,hne⟩ := Finset.mem_sdiff.mp he
    exact ShapeReplace.outside hB (hs x hx) (hP x hx) (Finset.mem_sdiff.mpr
      ⟨he,fun h => hne (Finset.mem_biUnion.mpr ⟨x,hx,h⟩)⟩) (lt_add_of_pos_right _ ht)
  intro y hy h
  obtain ⟨e,he,hy⟩ := hB.1.covers y hy
  refine ⟨e,Finset.mem_sdiff.mpr ⟨he,?_⟩,hy⟩
  intro hm
  obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨hl,_,hr⟩ := (hP x hx).proper _ he
  exact h x hx ⟨hl.trans hy.1,hy.2.trans_le hr⟩

theorem restore (hs : ∀ x ∈ G, P x ⊆ B) :
    glue (B \ G.biUnion P) G P = B := by
  apply Finset.sdiff_union_of_subset
  intro e he
  obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp he
  exact hs x hx he

end OracleCount.Penalised.Extreme.Fast.SlopeSumFrame
