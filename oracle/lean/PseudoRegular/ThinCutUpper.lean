module

public import PseudoRegular.ThinCutCount
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {A D Z : Set ℝ} {B X Y : Bins} {a b s : ℝ} {r : Bool}

def thinGlue (X Y : Bins) (a b : ℝ) : Bins :=
  if a < b then insert (a,b) (X ∪ Y) else X ∪ Y

theorem mem_thinGlue {e : ℝ × ℝ} :
    e ∈ thinGlue X Y a b ↔ e ∈ X ∨ e ∈ Y ∨ a < b ∧ e = (a,b) := by
  by_cases hab : a < b <;> simp [thinGlue,hab]
  tauto

theorem ThinCover.glue (hX : ThinCover A X) (hY : ThinCover D Y)
    (ha : IsGreatest A a) (hb : IsLeast D b) (hab : a ≤ b) :
    ThinCover (A ∪ D) (thinGlue X Y a b) := by
  have hl : ∀ e ∈ X, e.2 ≤ a := fun _ he => ha.2 (hX.knots _ he).2.2
  have hr : ∀ e ∈ Y, b ≤ e.1 := fun _ he => hb.2 (hY.knots _ he).2.1
  constructor
  · intro e he
    rcases mem_thinGlue.mp he with he|he|⟨hlt,rfl⟩
    · obtain ⟨h1,h2,h3⟩ := hX.knots _ he
      exact ⟨h1, Or.inl h2, Or.inl h3⟩
    · obtain ⟨h1,h2,h3⟩ := hY.knots _ he
      exact ⟨h1, Or.inr h2, Or.inr h3⟩
    exact ⟨hlt, Or.inl ha.1, Or.inr hb.1⟩
  · intro e he f hf
    rcases mem_thinGlue.mp he with he|he|⟨_,rfl⟩ <;>
      rcases mem_thinGlue.mp hf with hf|hf|⟨_,rfl⟩
    · exact hX.sep _ he _ hf
    · exact Or.inr (Or.inl ((hl _ he).trans (hab.trans (hr _ hf))))
    · exact Or.inr (Or.inl (hl _ he))
    · exact Or.inr (Or.inr ((hl _ hf).trans (hab.trans (hr _ he))))
    · exact hY.sep _ he _ hf
    · exact Or.inr (Or.inr (hr _ he))
    · exact Or.inr (Or.inr (hl _ hf))
    · exact Or.inr (Or.inl (hr _ hf))
    exact Or.inl rfl
  intro x hx y hy t ht ht'
  rcases lt_or_ge t a with h1|h1
  · have h2 : x ∈ A := (show x ∈ A ∨ x ∈ D from hx).resolve_right
      (fun hv => h1.not_ge (hab.trans ((hb.2 hv).trans ht)))
    obtain ⟨e,he,hv⟩ := hX.covers x h2 a ha.1 t ht h1
    exact ⟨e,mem_thinGlue.mpr (Or.inl he),hv⟩
  rcases lt_or_ge t b with h2|h2
  · exact ⟨(a,b),mem_thinGlue.mpr (Or.inr (Or.inr ⟨h1.trans_lt h2,rfl⟩)),h1,h2⟩
  have h3 : y ∈ D := (show y ∈ A ∨ y ∈ D from hy).resolve_left
    (fun hv => ht'.not_ge ((ha.2 hv).trans h1))
  obtain ⟨e,he,hv⟩ := hY.covers b hb.1 y h3 t h2 ht'
  exact ⟨e,mem_thinGlue.mpr (Or.inr (Or.inl he)),hv⟩

theorem thinCount_glue (r : Bool) (X Y : Bins) (a b : ℝ) :
    thinCount r (thinGlue X Y a b) ≤ thinCount r X + thinCount r Y + 1 := by
  unfold thinGlue
  split
  · exact (thinCount_insert _ _ _).trans (Nat.add_le_add_right (thinCount_union _ _ _) _)
  exact (thinCount_union _ _ _).trans (Nat.le_succ _)

theorem ThinCover.cubes_glue (hX : ThinCover A X) (hY : ThinCover D Y)
    (ha : IsGreatest A a) (hb : IsLeast D b) (hab : a ≤ b) :
    thinCubes (thinGlue X Y a b) ≤ thinCubes X + thinCubes Y + (b-a)^3/12 := by
  have hd : Disjoint X Y := by
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    exact (hX.knots _ he).1.not_ge
      ((ha.2 (hX.knots _ he).2.2).trans (hab.trans (hb.2 (hY.knots _ hf).2.1)))
  rw [← thinCubes_union hd]
  unfold thinGlue
  split
  · rw [add_comm]
    exact thinCubes_insert_le _ hab
  exact le_add_of_nonneg_right (div_nonneg (pow_nonneg (sub_nonneg.mpr hab) _) (by norm_num))

theorem thinRaw_cut_upper (r : Bool) (hs : 0 ≤ s) (hA : IsCompact A) (hD : IsCompact D)
    (ha : IsGreatest A a) (hb : IsLeast D b) (hab : a ≤ b) :
    thinRaw r s (A ∪ D) ≤ thinRaw r s A + thinRaw r s D + (b-a)^3/12 + s := by
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  refine le_thinRaw hA fun X hX => ?_
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  refine le_thinRaw hD fun Y hY => ?_
  have hc := hX.cubes_glue hY ha hb hab
  have hn : (thinCount r (thinGlue X Y a b) : ℝ) ≤ thinCount r X + (thinCount r Y : ℝ) + 1 :=
    by exact_mod_cast thinCount_glue r X Y a b
  have hu := thinRaw_le (r := r) hs (hX.glue hY ha hb hab)
  linarith only [hu,hc,mul_le_mul_of_nonneg_left hn hs]

end OracleCount.PseudoRegular
