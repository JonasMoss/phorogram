module

public import PseudoRegular.RunPattern
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular


/-- A finite partition between the extremes of Z. Empty and singleton
sets have an empty partition. -/
structure ThinCover (Z : Set ℝ) (B : Bins) : Prop where
  knots : KnotsIn B Z
  sep : ∀ e ∈ B, ∀ f ∈ B, e = f ∨ e.2 ≤ f.1 ∨ f.2 ≤ e.1
  covers : ∀ x ∈ Z, ∀ y ∈ Z, ∀ t : ℝ, x ≤ t → t < y → ∃ e ∈ B, e.1 ≤ t ∧ t < e.2

def thinCubes (B : Bins) : ℝ := ∑ e ∈ B, (e.2-e.1)^3/12

def thinCount (r : Bool) (B : Bins) : ℕ := if r then runs B else B.card

def thinRaw (r : Bool) (s : ℝ) (Z : Set ℝ) : ℝ :=
  ⨅ B : {B // ThinCover Z B}, (thinCubes B + s * thinCount r B)

/-- Subtract the infimal unpriced cube cost to account for gaps. -/
def thinCost (r : Bool) (s : ℝ) (Z : Set ℝ) : ℝ := thinRaw r s Z - thinRaw false 0 Z

variable {Z : Set ℝ} {B : Bins} {s a : ℝ} {r : Bool}


theorem ThinCover.empty (hz : Z.Subsingleton) : ThinCover Z ∅ where
  knots := by simp [KnotsIn]
  sep := by simp
  covers := by
    intro x hx y hy t hl hr
    exact ((hl.trans_lt hr).ne (hz hx hy)).elim

theorem ThinCover.one (hc : IsCompact Z) (hn : Z.Nonempty) (hl : sInf Z < sSup Z) :
    ThinCover Z {(sInf Z, sSup Z)} where
  knots := by simpa [KnotsIn] using And.intro hl (And.intro (hc.sInf_mem hn) (hc.sSup_mem hn))
  sep := by simp
  covers := by
    intro x hx y hy t h1 h2
    exact ⟨_,Finset.mem_singleton_self _,(csInf_le hc.bddBelow hx).trans h1,
      h2.trans_le (le_csSup hc.bddAbove hy)⟩

theorem thinCover_nonempty (hc : IsCompact Z) : Nonempty {B // ThinCover Z B} := by
  by_cases hl : sInf Z < sSup Z
  · have hn : Z.Nonempty := by
      by_contra! h
      simp [h] at hl
    exact ⟨_,ThinCover.one hc hn hl⟩
  refine ⟨_,ThinCover.empty fun x hx y hy => ?_⟩
  exact le_antisymm ((le_csSup hc.bddAbove hx).trans
    ((le_of_not_gt hl).trans (csInf_le hc.bddBelow hy))) ((le_csSup hc.bddAbove hy).trans
      ((le_of_not_gt hl).trans (csInf_le hc.bddBelow hx)))

theorem thinCubes_nonneg (hb : ThinCover Z B) : 0 ≤ thinCubes B :=
  Finset.sum_nonneg fun e he => div_nonneg (pow_nonneg (sub_nonneg.mpr
    (hb.knots e he).1.le) _) (by norm_num)

theorem thinRaw_le (hs : 0 ≤ s) (hb : ThinCover Z B) :
    thinRaw r s Z ≤ thinCubes B + s * thinCount r B :=
  ciInf_le (f := fun b : {B // ThinCover Z B} => thinCubes b + s * thinCount r b)
    ⟨0,by rintro _ ⟨b,rfl⟩; exact add_nonneg (thinCubes_nonneg b.2) (mul_nonneg hs (Nat.cast_nonneg _))⟩ ⟨B,hb⟩

theorem le_thinRaw (hc : IsCompact Z)
    (h : ∀ B, ThinCover Z B → a ≤ thinCubes B + s * thinCount r B) : a ≤ thinRaw r s Z := by
  have := thinCover_nonempty hc
  exact le_ciInf fun b => h _ b.2

theorem thinRaw_nonneg (hs : 0 ≤ s) (hc : IsCompact Z) : 0 ≤ thinRaw r s Z :=
  le_thinRaw hc fun _ hb => add_nonneg (thinCubes_nonneg hb)
    (mul_nonneg hs (Nat.cast_nonneg _))

theorem thinCost_nonneg (hs : 0 ≤ s) (hc : IsCompact Z) : 0 ≤ thinCost r s Z :=
  sub_nonneg.mpr (le_thinRaw hc fun B hb =>
    (thinRaw_le (r := false) (le_refl 0) hb).trans (by
      rw [zero_mul,add_zero]; exact le_add_of_nonneg_right (by positivity)))

end OracleCount.PseudoRegular
