module
public import GridCounts.StableStrip
import Mathlib.Tactic

/-! # Packing profitable splits across empty strips

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The margin D needed to insert a knot and the length s used in
packing the incoming bins may differ. This allows a single strip
to extend over many short bins.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def stripCenters (u H D : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range (j-1)).filter fun i => ∃ a b, stripHole u H D W x j a (i+1) b ∧
    stripRun H W x a b y m

def stripStarts (u H D : ℝ) (M : ℕ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range j).filter fun i => i+1+M ≤ j ∧ stripRun H W x (i+1) (i+1+M) y m ∧
    ∃ a c b, i+1 ≤ a ∧ b ≤ i+1+M ∧ stripHole u H D W x j a c b

variable {l r u H D s γ : ℝ} {x y : ℕ → ℝ} {W : ℝ → ℝ} {j m M : ℕ}

theorem stripStarts_le :
    (stripStarts u H D M W x j y m).card ≤ M*(stripCenters u H D W x j y m).card := by
  let C := stripCenters u H D W x j y m
  let I := fun v => C.image (fun k => k-v)
  have hcov : stripStarts u H D M W x j y m ⊆ (range M).biUnion I := by
    intro i hi
    obtain ⟨_,hbj,hr,a,c,b,ha,hb,hole⟩ := mem_filter.mp hi
    have hac := hole.1
    have hcb := hole.2.1
    have hc : c-1 ∈ C := mem_filter.mpr ⟨mem_range.mpr (by omega),a,b,by
      rw [show c-1+1 = c by omega]
      exact ⟨hole,hr.restrict ha hb⟩⟩
    exact mem_biUnion.mpr ⟨c-1-i,mem_range.mpr (by omega),mem_image.mpr ⟨c-1,hc,by omega⟩⟩
  refine (card_le_card hcov).trans (card_biUnion_le.trans ((sum_le_sum (fun v (_ : v ∈ range M) =>
    show (I v).card ≤ C.card from card_image_le)).trans ?_))
  simp [C]

theorem turnNear.strip_count (hy : turnNear (latticeSites 0 u) l r γ W y m)
    (hx : Route (latticeSites 0 u) l r x j) (hu : 0 < u) (hs : 0 < s)
    (hD : s ≤ D) (hH : H ≤ D^2/4) (d : ℝ) :
    ((stripCenters u H D W x j y m).card:ℝ) ≤ (deleteExceptions W s d x j).card +
      8*γ/(s*D^2) := by
  let C := stripCenters u H D W x j y m
  let B := deleteExceptions W s d x j
  have hf := sampleSites_finite 0 l r hu
  have hl : l ∈ latticeSites 0 u := hx.left ▸ hx.mem 0 (Nat.zero_le _)
  have hD' := hs.trans_le hD
  have h : ((C \ B).card:ℝ)*s*(D^2/8) ≤ γ := by
    refine (hx.height_charge hy.1 _ (fun n =>
      edgeExcess (latticeSites 0 u) l (fee W id 0) (y n) (y (n+1)))
      (by positivity) ?_ ?_).trans ?_
    · intro n hn
      exact edgeExcess_nonneg hf hl (hy.1.site hn.le) (hy.1.site hn) (hy.1.inc n hn) _
    · intro i hi
      obtain ⟨hi,hb⟩ := mem_sdiff.mp hi
      obtain ⟨hi,a,b,hole,hr⟩ := mem_filter.mp hi
      have hij := mem_range.mp hi
      have hw : s < x (i+1)-x i := lt_of_not_ge fun h =>
        hb (mem_filter.mpr ⟨hi,Or.inl h⟩)
      obtain ⟨n,hn,h₁,h₂,h₃⟩ := hole.skip hx hy.1 hu hr
      refine ⟨by omega,hw.le,n,hn,by linarith only [h₁,hD],by linarith only [h₂,hD'],?_⟩
      exact height_gain hD' hf hl (hy.1.site hn.le) (hy.1.site hn)
        (hx.mem _ (by omega)) h₁ h₂ (h₃.trans hH)
    · rw [hy.1.edgeExcess_sum]
      exact sub_le_iff_le_add'.mpr hy.2
  have hc : ((C \ B).card:ℝ) ≤ 8*γ/(s*D^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h]
  have hcov : C ⊆ B ∪ (C \ B) := by
    intro i hi
    by_cases hb : i ∈ B
    · exact mem_union_left _ hb
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hb⟩)
  have hle := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hcov).trans (card_union_le _ _))
  rw [Nat.cast_add] at hle
  exact hle.trans (add_le_add le_rfl hc)

end OracleCount.GridCone
