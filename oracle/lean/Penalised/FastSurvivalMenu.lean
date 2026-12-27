module
public import Penalised.FastSurvivalSafe
public import Penalised.FastShapePatch
public import Penalised.FastRefreshGrid
import Mathlib.Tactic

/-! The full bounded-width grid menu. Feasibility of a two-bin move follows from its new lengths and the grid alignment of the proposed cut. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalMenu
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local PressureGrid PressureGaussian SurvivalConfidence RefreshCut
open scoped Classical

variable {m : ℕ} (G : Grid m)

def legal (D : Bins) := Patch (vertex G) 0 (m*G.step) D ∧
  ∀ e ∈ D, e.2-e.1 ∈ Icc (1/2:ℝ) 2

def Full := ∀ D, D ∈ G.menu ↔ legal G D

def vertices := Finset.univ.image (point G)

def listMenu := ((vertices G ×ˢ vertices G).powerset).filter (legal G)

theorem mem (D : Bins) : D ∈ listMenu G ↔ legal G D := by
  rw [listMenu,Finset.mem_filter,Finset.mem_powerset]
  refine and_iff_right_of_imp fun hd e he => ?_
  have hs {x} (hx : vertex G x) : x ∈ vertices G := by
    obtain ⟨i,rfl⟩ := hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact Finset.mem_product.mpr ⟨hs (hd.1.knots _ he).1,hs (hd.1.knots _ he).2⟩

def complete {D : Bins} (hd : legal G D) : Grid m :=
  { G with menu := listMenu G, nonempty := ⟨D,(mem G D).mpr hd⟩ }

theorem full {D : Bins} (hd : legal G D) : Full (complete G hd) := mem G

variable {G} {D : Bins} {l c r y : ℝ}

theorem Full.half (hg : Full G) : RefreshGrid.HalfWidth G := by
  have := G.pos
  have := G.size
  intro D hd
  have h := (hg D).mp hd
  refine ⟨fun e he => (h.2 e he).1,?_⟩
  exact (ShapePatch.sum_length h.1 (by positivity)).trans_le (by simp)

def rest (D : Bins) (l c r : ℝ) := (D.erase (l,c)).erase (c,r)

theorem outside (hd : legal G D) (hl : (l,c) ∈ D) (hr : (c,r) ∈ D)
    {e : ℝ × ℝ} (he : e ∈ rest D l c r) : e.2 ≤ l ∨ r ≤ e.1 := by
  obtain ⟨hne,h⟩ := Finset.mem_erase.mp he
  obtain ⟨hne',h⟩ := Finset.mem_erase.mp h
  have h₁ : e.2 ≤ l ∨ c ≤ e.1 := (hd.1.sep _ h _ hl).resolve_left hne'
  have h₂ : e.2 ≤ c ∨ r ≤ e.1 := (hd.1.sep _ h _ hr).resolve_left hne
  exact h₁.imp_right fun hc => h₂.resolve_left
    (fun h' => (hd.1.proper _ h).2.1.not_ge (h'.trans hc))

theorem replace (hd : legal G D) (hl : (l,c) ∈ D) (hr : (c,r) ∈ D)
    (hy : vertex G y) (h₁ : y-l ∈ Icc (1/2:ℝ) 2) (h₂ : r-y ∈ Icc (1/2:ℝ) 2) :
    legal G (RefreshCut.pair (rest D l c r) l y r) := by
  have hl' : 0 ≤ l := (hd.1.proper _ hl).1
  have hr' : r ≤ m*G.step := (hd.1.proper _ hr).2.2
  have hly : l < y := by linarith [h₁.1]
  have hyr : y < r := by linarith [h₂.1]
  have old {e} (he : e ∈ rest D l c r) : e ∈ D :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2
  unfold RefreshCut.pair
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro e he
    simp only [Finset.mem_insert] at he
    rcases he with rfl|rfl|he
    · exact ⟨hl',hly,hyr.le.trans hr'⟩
    · exact ⟨hl'.trans hly.le,hyr,hr'⟩
    exact hd.1.proper _ (old he)
  · intro e he
    simp only [Finset.mem_insert] at he
    rcases he with rfl|rfl|he
    · exact ⟨(hd.1.knots _ hl).1,hy⟩
    · exact ⟨hy,(hd.1.knots _ hr).2⟩
    exact hd.1.knots _ (old he)
  · intro e he f hf
    simp only [Finset.mem_insert] at he hf
    rcases he with rfl|rfl|he <;> rcases hf with rfl|rfl|hf
    · exact Or.inl rfl
    · exact Or.inr (Or.inl le_rfl)
    · exact Or.inr ((outside hd hl hr hf).symm.imp_left hyr.le.trans)
    · exact Or.inr (Or.inr le_rfl)
    · exact Or.inl rfl
    · exact Or.inr ((outside hd hl hr hf).symm.imp_right fun h => h.trans hly.le)
    · exact Or.inr ((outside hd hl hr he).imp_right hyr.le.trans)
    · exact Or.inr ((outside hd hl hr he).imp_left fun h => h.trans hly.le)
    exact hd.1.sep _ (old he) _ (old hf)
  · intro t ht
    by_cases h : t ∈ Ico l r
    · rcases lt_or_ge t y with h'|h'
      · exact ⟨(l,y),by simp, h.1,h'⟩
      exact ⟨(y,r),by simp,h',h.2⟩
    obtain ⟨e,he,ht'⟩ := hd.1.covers t ht
    have hne : e ≠ (l,c) := by
      rintro rfl
      exact h ⟨ht'.1,ht'.2.trans (hd.1.proper _ hr).2.1⟩
    have hne' : e ≠ (c,r) := by
      rintro rfl
      exact h ⟨(hd.1.proper _ hl).2.1.le.trans ht'.1,ht'.2⟩
    exact ⟨e,by simp [rest,hne,hne',he],ht'⟩
  intro e he
  simp only [Finset.mem_insert] at he
  rcases he with rfl|rfl|he
  · exact h₁
  · exact h₂
  exact hd.2 _ (old he)

theorem Full.move (hg : Full G) {z : Vec m}
    (hl : (l,c) ∈ select G z) (hr : (c,r) ∈ select G z)
    (hy : vertex G y) (h₁ : y-l ∈ Icc (1/2:ℝ) 2) (h₂ : r-y ∈ Icc (1/2:ℝ) 2) :
    Move G z l c r y := by
  have hd := (hg _).mp ((winner G).mem z)
  have hly : l < y := by linarith [h₁.1]
  have hyr : y < r := by linarith [h₂.1]
  refine ⟨⟨(hd.1.proper _ hl).2.1,(hd.1.proper _ hr).2.1⟩,⟨hly,hyr⟩,
    rest (select G z) l c r,by simp [rest],by simp [rest],?_,?_,?_,
    (hg _).mpr (replace hd hl hr hy h₁ h₂)⟩
  · intro he
    rcases outside hd hl hr he with h|h
    · exact hly.not_ge h
    · exact (hly.trans hyr).not_ge h
  · intro he
    rcases outside hd hl hr he with h|h
    · exact (hly.trans hyr).not_ge h
    · exact hyr.not_ge h
  unfold RefreshCut.pair rest
  rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨?_,hr⟩),Finset.insert_erase hl]
  exact fun h => (hd.1.proper _ hl).2.1.ne (congrArg Prod.fst h.symm)

end OracleCount.Penalised.Extreme.Fast.SurvivalMenu
