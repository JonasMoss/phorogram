module

public import PseudoRegular.ThinStride
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open AlmostSure

variable {Z : Set ℝ} {x y z d c : ℝ} {r : Bool} {n : ℕ} {B : Bins}

/-- The first run must have the width of the initial bin. -/
def ThinLeading (r : Bool) (Z : Set ℝ) (n : ℕ) (x y c d : ℝ) : Prop :=
  ∃ m, n = m+1 ∧ ∃ z, ThinStride r Z x z d ∧ ThinTrace r Z m z y (c - (z-x)*d^2/12)

theorem ThinLeading.trace (h : ThinLeading r Z n x y c d) : ThinTrace r Z n x y c := by
  obtain ⟨m,rfl,z,h1,h2⟩ := h
  exact ⟨z,d,h1,h2⟩

theorem thin_erase_first (hb : PartOn x z B) (he : (x,y) ∈ B) :
    PartOn y z (B.erase (x,y)) := by
  suffices (B.filter fun e => y ≤ e.1) = B.erase (x,y) by
    rw [← this]
    exact hb.right_of he
  ext e
  simp only [Finset.mem_erase,Finset.mem_filter]
  have hx : x < y := (hb.proper _ he).2.1
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨by rintro rfl; exact hx.not_ge h2,h1⟩
  rintro ⟨hn,h1⟩
  rcases hb.sep _ h1 _ he with h|h|h
  · exact (hn h).elim
  · exact ((hb.proper e h1).2.1.not_ge (h.trans (hb.proper e h1).1)).elim
  exact ⟨h1,h⟩

theorem thin_first_count (r : Bool) (hb : PartOn x z B) (he : (x,y) ∈ B) :
    thinCount r B = thinCount r (B.erase (x,y)) + 1 ∨
    (r = true ∧ (y,2*y-x) ∈ B.erase (x,y) ∧ thinCount r B = thinCount r (B.erase (x,y))) := by
  have hcard := Finset.card_erase_add_one he
  cases r
  · exact Or.inl hcard.symm
  let D := B.erase (x,y)
  let f := (y,2*y-x)
  have hx : x < y := (hb.proper _ he).2.1
  have ht : (x,y) ∉ D := Finset.notMem_erase _ _
  have hp : prev (x,y) ∉ B := by
    intro h
    have h1 : x ≤ 2*x-y := (hb.proper _ h).1
    linarith
  have heq : runStarts B = insert (x,y) ((runStarts D).erase f) := by
    ext e
    have hv : prev e = (x,y) ↔ e = f := by
      simp only [prev,Prod.ext_iff,f]
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    by_cases h : e = (x,y)
    · subst e
      simp [mem_runStarts,he,hp]
    simp only [Finset.mem_insert,Finset.mem_erase,mem_runStarts,D]
    by_cases hf : e = f
    · rw [hv.mpr hf]
      simp [he,hf,f, show y ≠ x from hx.ne']
    have hne := mt hv.mp hf
    tauto
  have hn : (x,y) ∉ (runStarts D).erase f :=
    fun h => ht (mem_runStarts.mp (Finset.mem_of_mem_erase h)).1
  simp only [thinCount,ite_true,runs,heq,Finset.card_insert_of_notMem hn]
  by_cases hf : f ∈ runStarts D
  · exact Or.inr ⟨trivial,(mem_runStarts.mp hf).1,Finset.card_erase_add_one hf⟩
  exact Or.inl (by rw [Finset.erase_eq_of_notMem hf])

theorem thin_decompose (r : Bool) (hx : x ≤ z) (hb : PartOn x z B) (hk : KnotsIn B Z) :
    ThinTrace r Z (thinCount r B) x z (thinCubes B) ∧
    ∀ y, (x,y) ∈ B → ThinLeading r Z (thinCount r B) x z (thinCubes B) (y-x) := by
  induction B using Finset.strongInductionOn generalizing x with
  | _ B ih =>
    rcases hx.eq_or_lt with rfl|hx
    · have hem : B = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
        have := hb.proper _ he
        linarith
      subst B
      cases r <;> simp [thinCount,runs,runStarts,thinCubes,ThinTrace]
    suffices hs : ∀ y, (x,y) ∈ B →
        ThinLeading r Z (thinCount r B) x z (thinCubes B) (y-x) by
      obtain ⟨e,he,h1⟩ := hb.covers x ⟨le_rfl,hx⟩
      have heq : e.1 = x := le_antisymm h1.1 (hb.proper _ he).1
      exact ⟨(hs e.2 (by rw [← heq]; exact he)).trace,hs⟩

    intro y he
    let D := B.erase (x,y)
    obtain ⟨h1,h2⟩ := ih D (Finset.erase_ssubset he) (hb.proper _ he).2.2
      (thin_erase_first hb he) (fun e h => hk e (Finset.mem_of_mem_erase h))
    have heq : thinCubes B = thinCubes D + (y-x)^3/12 := by
      exact (Finset.sum_erase_add _ (fun e : ℝ × ℝ => (e.2-e.1)^3/12) he).symm
    obtain ⟨hxy,hx',hy⟩ := hk _ he
    change x < y at hxy
    rcases thin_first_count r hb he with h | ⟨rfl,hf,hc⟩
    · refine ⟨_,h,y,ThinStride.single r hx' hy hxy.le,?_⟩
      rwa [heq,show thinCubes D + (y-x)^3/12 - (y-x)*(y-x)^2/12 = thinCubes D by ring]
    obtain ⟨m,hm,v,hv,ht⟩ := h2 _ hf
    rw [show 2*y-x-y = y-x by ring] at hv ht
    refine ⟨m,hc.trans hm,v,hv.extend hx' (by ring),?_⟩
    rwa [heq,show thinCubes D + (y-x)^3/12 - (v-x)*(y-x)^2/12 =
        thinCubes D - (v-y)*(y-x)^2/12 by ring]

theorem ThinCover.part (h : ThinCover Z B) (hc : IsCompact Z) (hn : Z.Nonempty) :
    PartOn (sInf Z) (sSup Z) B where
  proper := fun _ he => ⟨csInf_le hc.bddBelow (h.knots _ he).2.1, (h.knots _ he).1,
    le_csSup hc.bddAbove (h.knots _ he).2.2⟩
  sep := h.sep
  covers := fun t ht => h.covers _ (hc.sInf_mem hn) _ (hc.sSup_mem hn) t ht.1 ht.2

end OracleCount.PseudoRegular
