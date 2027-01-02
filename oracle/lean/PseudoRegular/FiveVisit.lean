module

public import PseudoRegular.ThinSplit
public import PseudoRegular.FivePattern
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Z : Set ℝ} {B : Bins} {s r : Bool} {a l t x : ℝ}

/-- Covers less than one unit of cost above the infimum. -/
structure ThinNear (r : Bool) (Z : Set ℝ) (B : Bins) : Prop extends ThinCover Z B where
  cost : thinCubes B + thinCount r B < thinRaw r 1 Z + 1

theorem thinNear_exists (hc : IsCompact Z) (r : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, ThinNear r Z B ∧ thinCubes B + thinCount r B < thinRaw r 1 Z + ε := by
  have := thinCover_nonempty hc
  have h : thinRaw r 1 Z < thinRaw r 1 Z + min ε 1 :=
    lt_add_of_pos_right _ (lt_min hε one_pos)
  obtain ⟨⟨B,hB⟩,hb⟩ := exists_lt_of_ciInf_lt h
  rw [one_mul] at hb
  exact ⟨B,⟨hB, hb.trans_le (add_le_add_right (min_le_right _ _) _)⟩,
    hb.trans_le (add_le_add_right (min_le_left _ _) _)⟩

theorem thinCount_split_le (r : Bool) (B : Bins) (l x t : ℝ) :
    thinCount r (splitBin B l x t) ≤ thinCount r B + 3 := by
  cases r
  · simp only [thinCount,Bool.false_eq_true,ite_false,splitBin]
    have h1 := Finset.card_insert_le (l,x) (insert (x,t) (B.erase (l,t)))
    have h2 := Finset.card_insert_le (x,t) (B.erase (l,t))
    have h3 := Finset.card_erase_le (s := B) (a := (l,t))
    omega
  exact runs_split_le _ _ _ _

/-- Inserting an available knot at distance three from either end saves
at least four in cube cost. Even the run charge can rise by at most three. -/
theorem ThinNear.no_skip (h : ThinNear r Z B) (he : (l,t) ∈ B) (hx : x ∈ Z)
    (hl : 3 ≤ x-l) (ht : 3 ≤ t-x) : False := by
  have h1 : l < x := by linarith
  have h2 : x < t := by linarith
  have hi := thinRaw_le (r := r) (s := 1) zero_le_one (h.toThinCover.split he h1 h2 hx)
  rw [one_mul] at hi
  have hm : (thinCount r (splitBin B l x t) : ℝ) ≤ thinCount r B + 3 :=
    by exact_mod_cast thinCount_split_le r B l x t
  have hs : thinCubes B = (t-l)^3/12 + thinCubes (B.erase (l,t)) :=
    (Finset.add_sum_erase B (fun e => (e.2-e.1)^3/12) he).symm
  have hu : thinCubes (splitBin B l x t) ≤
      (x-l)^3/12 + ((t-x)^3/12 + thinCubes (B.erase (l,t))) :=
    (thinCubes_insert_le _ h1.le).trans (add_le_add le_rfl (thinCubes_insert_le _ h2.le))
  have hc := pattern_insert _ _ hl ht
  rw [show x-l+(t-x) = t-l by ring] at hc
  linarith [h.cost]

theorem fiveCenter_mem (s : Bool) (i : Fin 5) : 4 ≤ fiveCenter s i ∧ fiveCenter s i ≤ 24 := by
  cases s <;> fin_cases i <;> norm_num [fiveCenter]

theorem fiveCenter_sep (s : Bool) (i j : Fin 5) (hne : i ≠ j) :
    fiveCenter s i + 4 ≤ fiveCenter s j ∨ fiveCenter s j + 4 ≤ fiveCenter s i := by
  cases s <;> fin_cases i <;> fin_cases j <;> norm_num [fiveCenter] at *

theorem FivePattern.exclusion (h : FivePattern s a Z) (i : Fin 5) (hx : x ∈ Z) :
    |x - (a + fiveCenter s i)| ≤ 0.001 ∨
    x ≤ a + fiveCenter s i - 3.999 ∨ a + fiveCenter s i + 3.999 ≤ x := by
  obtain ⟨hl,hr⟩ := fiveCenter_mem s i
  by_cases ht : x ∈ Icc a (a+28)
  · obtain ⟨j,hj⟩ := h.2 _ hx ht
    by_cases he : i = j
    · subst j; exact .inl hj
    obtain ⟨hl',hr'⟩ := abs_le.mp hj
    rcases fiveCenter_sep s i j he with he'|he'
    · right; right; linarith
    · right; left; linarith
  simp only [mem_Icc,not_and_or,not_le] at ht
  rcases ht with ht|ht
  · right; left; linarith
  · right; right; linarith

/-- Every nearly optimal cover has a crossing between two consecutive
windows. The endpoints of this crossing may differ from the witnesses. -/
theorem FivePattern.cross (h : FivePattern s a Z) (hb : ThinNear r Z B) (i j : Fin 5)
    (hl : 4 ≤ fiveCenter s j - fiveCenter s i) (hr : fiveCenter s j - fiveCenter s i ≤ 6) :
    ∃ e ∈ B, |e.1 - (a + fiveCenter s i)| ≤ 0.001 ∧
      |e.2 - (a + fiveCenter s j)| ≤ 0.001 := by
  obtain ⟨u,hu,_⟩ := h.1
  obtain ⟨h1,h2⟩ := abs_le.mp (hu i).2
  obtain ⟨h3,h4⟩ := abs_le.mp (hu j).2
  obtain ⟨⟨x,y⟩,he,hx,hy⟩ := hb.covers _ (hu i).1 _ (hu j).1
    (a + (fiveCenter s i+fiveCenter s j)/2) (by linarith) (by linarith)
  dsimp only at hx hy
  obtain ⟨_,hxz,hyz⟩ := hb.knots _ he
  have hx' : |x - (a + fiveCenter s i)| ≤ 0.001 ∨ x ≤ a + fiveCenter s i - 3.999 :=
    (h.exclusion i hxz).imp_right fun h => h.resolve_right (by linarith)
  have hy' : |y - (a + fiveCenter s j)| ≤ 0.001 ∨ a + fiveCenter s j + 3.999 ≤ y :=
    (h.exclusion j hyz).imp_right fun h => h.resolve_left (by linarith)
  have hy₀ : a + fiveCenter s j - 0.001 ≤ y := by
    rcases hy' with hy'|hy'
    · linarith [(abs_le.mp hy').1]
    · linarith
  have hx₀ : x ≤ a + fiveCenter s i + 0.001 := by
    rcases hx' with hx'|hx'
    · linarith [(abs_le.mp hx').2]
    · linarith
  refine ⟨(x,y),he,hx'.resolve_right fun hx => ?_,hy'.resolve_right fun hy => ?_⟩
  · exact hb.no_skip he (hu i).1 (by linarith) (by linarith)
  · exact hb.no_skip he (hu j).1 (by linarith) (by linarith)

end OracleCount.PseudoRegular
