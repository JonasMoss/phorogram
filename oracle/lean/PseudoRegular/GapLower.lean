module

public import PseudoRegular.ThinSet
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- Endpoint pairs of the open gaps of a closed set inside its convex hull. -/
def thinGaps (Z : Set ℝ) : Set (ℝ × ℝ) :=
  {e | e.1 ∈ Z ∧ e.2 ∈ Z ∧ e.1 < e.2 ∧ Disjoint Z (Ioo e.1 e.2)}

def gapCube (e : ℝ × ℝ) : ℝ := (e.2-e.1)^3/12

variable {Z : Set ℝ}

theorem gapCube_pos (e : thinGaps Z) : 0 < gapCube e :=
  div_pos (pow_pos (sub_pos.mpr e.2.2.2.1) _) (by norm_num)

theorem thinGaps_sep {e f : thinGaps Z} (hne : e ≠ f) :
    e.val.2 ≤ f.val.1 ∨ f.val.2 ≤ e.val.1 := by
  by_contra! h
  have he := Set.disjoint_left.mp e.2.2.2.2
  have hf := Set.disjoint_left.mp f.2.2.2.2
  exact hne (Subtype.ext (Prod.ext
    (le_antisymm (le_of_not_gt fun ht => hf e.2.1 ⟨ht,h.2⟩)
      (le_of_not_gt fun ht => he f.2.1 ⟨ht,h.1⟩))
    (le_antisymm (le_of_not_gt fun ht => he f.2.2.1 ⟨h.2,ht⟩)
      (le_of_not_gt fun ht => hf e.2.2.1 ⟨h.1,ht⟩))))

/-- The disjoint gaps inside a given interval cost at most its single cube. -/
theorem gapCube_sum_le (S : Finset (thinGaps Z)) {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ e ∈ S, x ≤ e.val.1 ∧ e.val.2 ≤ y) :
    ∑ e ∈ S, gapCube e ≤ gapCube (x,y) := by
  classical
  induction S using Finset.induction_on_max_value (fun e : thinGaps Z => e.val.1) generalizing y with
  | empty =>
    rw [Finset.sum_empty]
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr hxy) _) (by norm_num)
  | insert e S he hm ih =>
    have ⟨hl,hr⟩ := h e (Finset.mem_insert_self _ _)
    have hd := e.2.2.2.1
    have hi := ih hl (fun f hf => ⟨(h f (Finset.mem_insert_of_mem hf)).1,
      (thinGaps_sep (show f ≠ e from fun heq => he (heq ▸ hf))).resolve_right
        (not_le.mpr ((hm f hf).trans_lt hd))⟩)
    rw [Finset.sum_insert he]
    refine (add_le_add le_rfl hi).trans ?_
    simp only [gapCube]
    have hm' := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hl))
      (sub_nonneg.mpr (hl.trans hd.le))
    linarith only [hm',pow_le_pow_left₀ (sub_nonneg.mpr (hl.trans hd.le))
      (sub_le_sub hr (le_refl x)) 3]

/-- Every gap belongs to a single bin, since an interior knot would lie in Z. -/
theorem gapCube_sum_le_thinCubes (S : Finset (thinGaps Z))
    {B : Bins} (hb : ThinCover Z B) : ∑ e ∈ S, gapCube e ≤ thinCubes B := by
  have hex : ∀ e : thinGaps Z, ∃ b ∈ B, b.1 ≤ e.val.1 ∧ e.val.2 ≤ b.2 := by
    intro e
    obtain ⟨b,hm,hl,hr⟩ := hb.covers _ e.2.1 _ e.2.2.1 _ le_rfl e.2.2.2.1
    exact ⟨b,hm,hl,le_of_not_gt fun h =>
      Set.disjoint_left.mp e.2.2.2.2 (hb.knots b hm).2.2 ⟨hr,h⟩⟩
  choose g hg h using hex
  rw [← Finset.sum_fiberwise_of_maps_to (fun e (_ : e ∈ S) => hg e)]
  refine Finset.sum_le_sum fun b hB => gapCube_sum_le _ (hb.knots b hB).1.le ?_
  intro e he
  rw [← (Finset.mem_filter.mp he).2]
  exact h e

/-- The gap contribution is finite and survives every finite choice of knots. -/
theorem gapCubes_lower (hc : IsCompact Z) :
    Summable (fun e : thinGaps Z => gapCube e) ∧
    ∑' e : thinGaps Z, gapCube e ≤ thinRaw false 0 Z := by
  have hm : ∀ S : Finset (thinGaps Z), ∑ e ∈ S, gapCube e ≤ thinRaw false 0 Z :=
    fun S => le_thinRaw hc fun B hb => by simpa using gapCube_sum_le_thinCubes S hb
  have hn : 0 ≤ fun e : thinGaps Z => gapCube e := fun e => (gapCube_pos e).le
  exact ⟨summable_of_sum_le hn hm, Real.tsum_le_of_sum_le hn hm⟩

theorem thinGaps_countable (hc : IsCompact Z) : (thinGaps Z).Countable := by
  apply Set.countable_coe_iff.mp
  apply Set.countable_univ_iff.mp
  exact (gapCubes_lower hc).1.countable_support.mono fun e _ => (gapCube_pos e).ne'

end OracleCount.PseudoRegular
