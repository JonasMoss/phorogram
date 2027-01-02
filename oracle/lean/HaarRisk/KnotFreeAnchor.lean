module

public import HaarRisk.KnotFreePatch
import Mathlib.Tactic

/-! # Inserting anchors in a feasible partition

See oracle/notes/knot-stein.md, "Three peaks force a movable cut". -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
open Set
variable {δ L x l r p : ℝ} {B : Bins}

def pair (l x r : ℝ) : Bins := {(l,x)} ∪ {(x,r)}

theorem pair_piece (hl : l < x) (hr : x < r) : Piece l r (pair l x r) :=
  (Patch.singleton hl trivial trivial).append (Patch.singleton hr trivial trivial) hl.le hr.le

theorem pair_width (hl : δ ≤ x-l) (hr : δ ≤ r-x) :
    ∀ e ∈ pair l x r, δ ≤ e.2 - e.1 := by
  intro e he
  simp only [pair, Finset.mem_union, Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact hl
  · exact hr

theorem pair_score (hl : l < x) (hr : x < r) (Y : ℝ → ℝ) (p : ℝ) :
    score Y p (pair l x r) = (energy Y l x - p) + (energy Y x r - p) := by
  have h₁ : Piece l x {(l,x)} := Patch.singleton hl trivial trivial
  have h₂ : Piece x r {(x,r)} := Patch.singleton hr trivial trivial
  rw [score,pair,Finset.sum_union (h₁.disjoint h₂),Finset.sum_singleton,Finset.sum_singleton]

theorem energy_tangent (Y : ℝ → ℝ) (m : ℝ) (h : l < r) :
    2*m*(Y r - Y l)-m^2*(r-l) ≤ energy Y l r := by
  rw [energy, le_div_iff₀ (sub_pos.mpr h)]
  linarith only [sq_nonneg (Y r-Y l-m*(r-l))]

theorem energy_eq (Y : ℝ → ℝ) (h : l < r) :
    let m := (Y r - Y l)/(r-l)
    energy Y l r = 2*m*(Y r - Y l)-m^2*(r-l) := by
  have hh := sub_pos.mpr h
  dsimp only [energy]
  field_simp
  ring

theorem split_le (Y : ℝ → ℝ) (hl : l < x) (hr : x < r) :
    energy Y l r ≤ energy Y l x + energy Y x r := by
  rw [energy_eq Y (hl.trans hr)]
  let m := (Y r - Y l)/(r-l)
  linarith only [energy_tangent Y m hl,energy_tangent Y m hr]

/-- Either retain a cut within δ of x or insert x at cost at most one price. -/
theorem anchor (hd : 0 < δ) (hp : 0 ≤ p) (hB : Valid δ L B)
    (hl : δ ≤ x) (hr : x+δ ≤ L) (Y : ℝ → ℝ) :
    ∃ C v, Valid δ L C ∧ score Y p B - p ≤ score Y p C ∧ |v-x| ≤ δ ∧
      IsKnot C v ∧ (∀ t, IsKnot B t → IsKnot C t) ∧
      (∀ t, IsKnot C t → IsKnot B t ∨ t = x) := by
  by_cases h : ∃ v, |v-x| ≤ δ ∧ IsKnot B v
  · obtain ⟨v,hv,hk⟩ := h
    exact ⟨B,v,hB,sub_le_self _ hp,hv,hk,fun _ ht => ht,fun _ ht => Or.inl ht⟩
  obtain ⟨⟨l,r⟩,he,ht⟩ := hB.1.covers x ⟨by linarith,by linarith⟩
  have h1 := left_knot hB.1 he
  have h2 := right_knot hB.1 he
  have hxl : l ≤ x := ht.1
  have hxr : x < r := ht.2
  have hxl' : δ < x-l := by
    by_contra! hc
    exact h ⟨l, abs_le.mpr ⟨by linarith,by linarith⟩,h1⟩
  have hxr' : δ < r-x := by
    by_contra! hc
    exact h ⟨r, abs_le.mpr ⟨by linarith,by linarith⟩,h2⟩
  have ltx : l < x := by linarith
  have ltr := ltx.trans hxr
  have hold : Piece l r {(l,r)} := Patch.singleton ltr trivial trivial
  obtain ⟨C,hC,hsc,hout,hin⟩ := change hB (Finset.singleton_subset_iff.mpr he) hold
    (pair_piece ltx hxr) (pair_width hxl'.le hxr'.le)
    (hB.1.proper _ he).1 (hB.1.proper _ he).2.2 ltr Y p
  refine ⟨C,x,hC,?_,by simp [hd.le],(hin _ ltx.le hxr.le).mp ?_,?_,?_⟩
  · rw [pair_score ltx hxr, show score Y p {(l,r)} = energy Y l r - p by simp [score]] at hsc
    linarith only [hsc,split_le Y ltx hxr]
  · exact right_knot (pair_piece ltx hxr)
      (show (l,x) ∈ pair l x r by simp [pair])
  · intro t hk
    by_cases htl : t ≤ l
    · exact (hout _ (Or.inl htl)).mpr hk
    exact (hout _ (Or.inr (hk _ he (not_le.mp htl)))).mpr hk
  · intro t hk
    by_cases ho : t ≤ l ∨ r ≤ t
    · exact Or.inl ((hout _ ho).mp hk)
    push Not at ho
    have h' := (hin _ ho.1.le ho.2.le).mpr hk
    have h₁ : x ≤ t := h' (l,x) (by simp [pair]) ho.1
    exact Or.inr (le_antisymm (le_of_not_gt (fun ht =>
      ho.2.not_ge (h' (x,r) (by simp [pair]) ht))) h₁)

end OracleCount.Knot.Free
