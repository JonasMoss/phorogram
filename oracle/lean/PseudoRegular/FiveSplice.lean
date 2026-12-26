module

public import PseudoRegular.FiveVisit
public import PseudoRegular.ThinCutLower
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Z : Set ℝ} {B K : Bins} {a b c d l r : ℝ}

def outerBins (B : Bins) (l r : ℝ) : Bins := B.filter (fun e => e.2 ≤ l ∨ r ≤ e.1)

def insertFour (K : Bins) (l b c d r : ℝ) : Bins :=
  insert (l,b) (insert (b,c) (insert (c,d) (insert (d,r) K)))

theorem insertFour_card (K : Bins) (l b c d r : ℝ) :
    (insertFour K l b c d r).card ≤ K.card + 4 := by
  unfold insertFour
  have h1 := Finset.card_insert_le (d,r) K
  have h2 := Finset.card_insert_le (c,d) (insert (d,r) K)
  have h3 := Finset.card_insert_le (b,c) (insert (c,d) (insert (d,r) K))
  have h4 := Finset.card_insert_le (l,b) (insert (b,c) (insert (c,d) (insert (d,r) K)))
  omega

theorem insertFour_cubes (K : Bins) (h1 : l ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ r)
    (h1' : b-l ≤ 4.002) (h2' : c-b ≤ 4.002) (h3' : d-c ≤ 4.002) (h4' : r-d ≤ 4.002) :
    thinCubes (insertFour K l b c d r) ≤ thinCubes K + 4*4.002^3/12 := by
  unfold insertFour
  refine (thinCubes_insert_le _ h1).trans ?_
  have h := (Odd.strictMono_pow (by decide : Odd 3) (R := ℝ)).monotone
  linarith [h h1',h h2',h h3',h h4',thinCubes_insert_le K h4,
    thinCubes_insert_le (insert (d,r) K) h3,
    thinCubes_insert_le (insert (c,d) (insert (d,r) K)) h2]

theorem insertFour_subset (K : Bins) (l b c d r : ℝ) : K ⊆ insertFour K l b c d r := by
  intro e he
  simp [insertFour,he]

theorem ThinCover.left_boundary (h : ThinCover Z B) {e : ℝ × ℝ} (he : e ∈ B) :
    ThinBoundary B e.1 := by
  intro f hf
  rcases h.sep f hf e he with rfl|h1|h1
  · exact Or.inr le_rfl
  · exact Or.inl h1
  · exact Or.inr ((h.knots _ he).1.le.trans h1)

theorem ThinCover.right_boundary (h : ThinCover Z B) {e : ℝ × ℝ} (he : e ∈ B) :
    ThinBoundary B e.2 := by
  intro f hf
  rcases h.sep f hf e he with rfl|h1|h1
  · exact Or.inl le_rfl
  · exact Or.inl (h1.trans (h.knots _ he).1.le)
  · exact Or.inr h1

/-- Replace every bin between two existing boundaries by a prescribed
sequence of four bins. No constraint on the gaps of the old list is needed. -/
theorem ThinCover.splice_four (h : ThinCover Z B) (hl : ThinBoundary B l)
    (hr : ThinBoundary B r) (hlz : l ∈ Z) (hbz : b ∈ Z) (hcz : c ∈ Z)
    (hdz : d ∈ Z) (hrz : r ∈ Z) (h1 : l < b) (h2 : b < c) (h3 : c < d) (h4 : d < r) :
    ThinCover Z (insertFour (outerBins B l r) l b c d r) := by
  constructor
  · intro e he
    simp only [insertFour,Finset.mem_insert,outerBins,Finset.mem_filter] at he
    rcases he with rfl|rfl|rfl|rfl|⟨he,_⟩
    · exact ⟨h1,hlz,hbz⟩
    · exact ⟨h2,hbz,hcz⟩
    · exact ⟨h3,hcz,hdz⟩
    · exact ⟨h4,hdz,hrz⟩
    exact h.knots _ he
  · intro e he f hf
    simp only [insertFour,Finset.mem_insert,outerBins,Finset.mem_filter] at he hf
    by_cases h' : e ∈ B ∧ f ∈ B
    · exact h.sep _ h'.1 _ h'.2
    grind
  · intro x hx y hy t ht ht'
    obtain ⟨e,he,he1,he2⟩ := h.covers x hx y hy t ht ht'
    by_cases hv : t < l ∨ r ≤ t
    · have houter : e ∈ outerBins B l r := by
        refine Finset.mem_filter.mpr ⟨he,?_⟩
        rcases hv with hv|hv
        · exact Or.inl ((hl _ he).resolve_right (not_le.mpr (he1.trans_lt hv)))
        · exact Or.inr ((hr _ he).resolve_left (not_le.mpr (hv.trans_lt he2)))
      exact ⟨e,insertFour_subset _ _ _ _ _ _ houter,he1,he2⟩
    push Not at hv
    simp only [insertFour,Finset.mem_insert]
    rcases lt_or_ge t b with h|h
    · exact ⟨(l,b),.inl rfl,hv.1,h⟩
    rcases lt_or_ge t c with h'|h'
    · exact ⟨(b,c),.inr (.inl rfl),h,h'⟩
    rcases lt_or_ge t d with h''|h''
    · exact ⟨(c,d),.inr (.inr (.inl rfl)),h',h''⟩
    exact ⟨(d,r),.inr (.inr (.inr (.inl rfl))),h'',hv.2⟩

/-- Four wide crossings between l and r are removed by the splice. -/
theorem ThinCover.outer_four (h : ThinCover Z B) {f : Fin 4 → ℝ × ℝ}
    (hf : ∀ i, f i ∈ B) (hi : Function.Injective f)
    (hl : ∀ i, l < (f i).2) (hr : ∀ i, (f i).1 < r)
    (hw : ∀ i, 3.998 ≤ (f i).2-(f i).1) :
    (outerBins B l r).card + 4 ≤ B.card ∧
      thinCubes (outerBins B l r) + 4*3.998^3/12 ≤ thinCubes B := by
  let A := Finset.univ.image f
  have ha : A ⊆ B := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact hf i
  have hd : Disjoint (outerBins B l r) A := by
    refine Finset.disjoint_left.mpr (fun e he ha => ?_)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp he).2.elim (hl i).not_ge (hr i).not_ge
  have hs : outerBins B l r ∪ A ⊆ B := Finset.union_subset (Finset.filter_subset _ _) ha
  have hc : A.card = 4 := by simp [A,Finset.card_image_of_injective _ hi]
  have hu : 4*3.998^3/12 ≤ thinCubes A := by
    have he : (∑ _i ∈ A, (3.998:ℝ)^3/12) = 4*3.998^3/12 := by
      rw [Finset.sum_const,hc,nsmul_eq_mul]
      norm_num
    rw [← he,thinCubes]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact div_le_div_of_nonneg_right
      ((Odd.strictMono_pow (by decide : Odd 3)).monotone (hw i)) (by norm_num)
  constructor
  · rw [← hc,← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card hs
  · refine (add_le_add le_rfl hu).trans ?_
    rw [← thinCubes_union hd]
    exact h.cubes_subset hs

end OracleCount.PseudoRegular
