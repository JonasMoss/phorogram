module
public import GridCounts.TieMeasurable
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # The greatest count discrepancy among optimal fits

For oracle/notes/ratio-one-general.md, §5, Step 3a.
Membership of a bin count is decided by comparing a constrained minimum
with the unrestricted minimum. This includes every minimizer in a tie
and does not require a measurable choice of paths.
-/

open Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def optimalBins (S : Set ℝ) (l r : ℝ) (F : ℝ → ℝ → ℝ) : Set ℕ :=
  {j | ∃ x, BestPath S F x j ∧ x 0 = l ∧ x j = r}

/-- Maximum absolute count difference on a nonempty finite grid interval. -/
def countGap (S : Set ℝ) (l r : ℝ) (F G : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun jk : ℕ × ℕ => |(jk.1:ℝ)-jk.2|) ''
    (optimalBins S l r F ×ˢ optimalBins S l r G))

variable {S : Set ℝ} {l r : ℝ} {F G : ℝ → ℝ → ℝ}
    {x y : ℕ → ℝ} {j k : ℕ}

/-- Closed-window counts in Corollary 3 include the extra endpoint. -/
theorem optimalBins_iff :
    j ∈ optimalBins S l r F ↔ j+1 ∈ optimalCounts S F l r := by
  have hcard {y : ℕ → ℝ} {m : ℕ} (hy : BestPath S F y m) : (y '' Iic m).ncard = m+1 := by
    have hm : StrictMonoOn y (Iic m) := fun _ _ _ hb hab => hy.mono hab hb
    rw [hm.injOn.ncard_image,ncard_Iic_nat]
  constructor
  · rintro ⟨y,hy,hl,hr⟩
    exact ⟨y,j,hl,hr,hy,hcard hy⟩
  · rintro ⟨y,m,hl,hr,hy,he⟩
    obtain rfl := Nat.add_right_cancel ((hcard hy).symm.trans he)
    exact ⟨y,hy,hl,hr⟩

theorem Route.length_le_card (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite) :
    j ≤ hs.toFinset.card := by
  have hm : (↑(Finset.range j) : Set ℕ) ⊆ Iic j := fun _ h => (Finset.mem_range.mp h).le
  rw [← Finset.card_range j]
  exact Finset.card_le_card_of_injOn x (fun _ h => hs.mem_toFinset.mpr (hx.site (hm h)))
    (hx.mono.injOn.mono hm)

theorem optimalBins_finite (hs : (S ∩ Icc l r).Finite) (F : ℝ → ℝ → ℝ) :
    (optimalBins S l r F).Finite := by
  refine (finite_Iic hs.toFinset.card).subset ?_
  rintro j ⟨x,hx,hl,hr⟩
  exact (hx.route hl hr).length_le_card hs

theorem optimalBins_nonempty (hs : (S ∩ Icc l r).Finite)
    (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r) (F : ℝ → ℝ → ℝ) :
    (optimalBins S l r F).Nonempty := by
  obtain ⟨x,j,hxl,hxr,hx⟩ := finite_best_path F hl hr hlr hs
  exact ⟨j,x,hx,hxl,hxr⟩

theorem le_countGap (hs : (S ∩ Icc l r).Finite) (hx : BestPath S F x j)
    (hy : BestPath S G y k) (hxl : x 0 = l) (hxr : x j = r) (hyl : y 0 = l) (hyr : y k = r) :
    |(j:ℝ)-k| ≤ countGap S l r F G :=
  le_csSup (((optimalBins_finite hs F).prod (optimalBins_finite hs G)).image _).bddAbove
    ⟨(j,k),⟨⟨x,hx,hxl,hxr⟩,⟨y,hy,hyl,hyr⟩⟩,rfl⟩

theorem countGap_attained (hs : (S ∩ Icc l r).Finite)
    (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r) (F G : ℝ → ℝ → ℝ) :
    ∃ x y j k, BestPath S F x j ∧ BestPath S G y k ∧
      x 0 = l ∧ x j = r ∧ y 0 = l ∧ y k = r ∧ countGap S l r F G = |(j:ℝ)-k| := by
  let d := fun jk : ℕ × ℕ => |(jk.1:ℝ)-jk.2|
  have hfin := ((optimalBins_finite hs F).prod (optimalBins_finite hs G)).image d
  have hne := ((optimalBins_nonempty hs hl hr hlr F).prod
    (optimalBins_nonempty hs hl hr hlr G)).image d
  obtain ⟨⟨j,k⟩,⟨⟨x,hx,hxl,hxr⟩,⟨y,hy,hyl,hyr⟩⟩,he⟩ :=
    hfin.isClosed.csSup_mem hne hfin.bddAbove
  exact ⟨x,y,j,k,hx,hy,hxl,hxr,hyl,hyr,he.symm⟩

theorem countGap_nonneg (hs : (S ∩ Icc l r).Finite)
    (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r) (F G : ℝ → ℝ → ℝ) :
    0 ≤ countGap S l r F G := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,he⟩ := countGap_attained hs hl hr hlr F G
  rw [he]
  exact abs_nonneg _

theorem countGap_le_card (hs : (S ∩ Icc l r).Finite)
    (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r) (F G : ℝ → ℝ → ℝ) :
    countGap S l r F G ≤ hs.toFinset.card := by
  obtain ⟨x,y,j,k,hx,hy,hxl,hxr,hyl,hyr,he⟩ := countGap_attained hs hl hr hlr F G
  rw [he,abs_sub_le_iff]
  exact ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans
    (Nat.cast_le.mpr ((hx.route hxl hxr).length_le_card hs)),
    (sub_le_self _ (Nat.cast_nonneg _)).trans
    (Nat.cast_le.mpr ((hy.route hyl hyr).length_le_card hs))⟩

theorem mem_optimalBins (hs : (S ∩ Icc l r).Finite) :
    j ∈ optimalBins S l r F ↔
      (edgeFamily S l r (fun _ i => i = j)).Nonempty ∧
        sInf (routeCosts S l r (fun _ i => i = j) F) =
          sInf (routeCosts S l r (fun _ _ => True) F) := by
  constructor
  · rintro ⟨x,hx,hl,hr⟩
    have h := hx.route hl hr
    have h₁ := h.minimum (P := fun _ i => i = j) rfl hs F
    have h₂ := h.minimum (P := fun _ _ => True) trivial hs F
    obtain ⟨y,k,hy,_,he⟩ := mem_routeCosts.mp h₂.1
    obtain ⟨z,m,hz,_,hz'⟩ := mem_routeCosts.mp h₁.1
    refine ⟨⟨_,x,j,h,rfl,rfl⟩,le_antisymm ?_ ?_⟩
    · exact (h₁.2 (mem_routeCosts.mpr ⟨x,j,h,rfl,rfl⟩)).trans
        ((hx.best y k (hy.left.trans hl.symm) (hy.right.trans hr.symm) hy.mem hy.inc).trans_eq he)
    · exact h₂.2 (mem_routeCosts.mpr ⟨z,m,hz,trivial,hz'⟩)
  · rintro ⟨⟨_,x,k,hx,rfl,_⟩,he⟩
    have h₁ := hx.minimum (P := fun _ i => i = k) rfl hs F
    have h₂ := hx.minimum (P := fun _ _ => True) trivial hs F
    obtain ⟨y,m,hy,rfl,hy'⟩ := mem_routeCosts.mp h₁.1
    refine ⟨y,⟨hy.mem,hy.inc,?_⟩,hy.left,hy.right⟩
    intro z i hl hr hm hi
    rw [hy',he]
    exact h₂.2 (mem_routeCosts.mpr
      ⟨z,i,⟨hl.trans hy.left,hr.trans hy.right,hm,hi⟩,trivial,rfl⟩)

variable {Ω : Type*} [MeasurableSpace Ω] {U V : Ω → ℝ → ℝ → ℝ}

theorem measurableSet_optimalBins (hs : (S ∩ Icc l r).Finite)
    (hU : ∀ u ∈ S ∩ Icc l r, ∀ v ∈ S ∩ Icc l r, u < v → Measurable (fun ω => U ω u v))
    (j : ℕ) : MeasurableSet {ω | j ∈ optimalBins S l r (U ω)} := by
  simp_rw [mem_optimalBins hs]
  exact (MeasurableSet.const _).inter (measurableSet_eq_fun
    (measurable_routeMinimum hs hU _) (measurable_routeMinimum hs hU _))

theorem measurable_countGap (hs : (S ∩ Icc l r).Finite)
    (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r)
    (hU : ∀ u ∈ S ∩ Icc l r, ∀ v ∈ S ∩ Icc l r, u < v → Measurable (fun ω => U ω u v))
    (hV : ∀ u ∈ S ∩ Icc l r, ∀ v ∈ S ∩ Icc l r, u < v → Measurable (fun ω => V ω u v)) :
    Measurable (fun ω => countGap S l r (U ω) (V ω)) := by
  refine measurable_of_Ioi fun b => ?_
  have he : (fun ω => countGap S l r (U ω) (V ω)) ⁻¹' Ioi b =
      ⋃ j : ℕ, ⋃ k : ℕ, {ω | j ∈ optimalBins S l r (U ω)} ∩
        {ω | k ∈ optimalBins S l r (V ω)} ∩ {ω | b < |(j:ℝ)-k|} := by
    ext ω
    simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro hb
      obtain ⟨x,y,j,k,hx,hy,hxl,hxr,hyl,hyr,h⟩ := countGap_attained hs hl hr hlr (U ω) (V ω)
      exact ⟨j,k,⟨⟨x,hx,hxl,hxr⟩,⟨y,hy,hyl,hyr⟩⟩,hb.trans_eq h⟩
    · rintro ⟨j,k,⟨⟨x,hx,hxl,hxr⟩,⟨y,hy,hyl,hyr⟩⟩,hb⟩
      exact hb.trans_le (le_countGap hs hx hy hxl hxr hyl hyr)
  rw [he]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
    ((measurableSet_optimalBins hs hU j).inter
      (measurableSet_optimalBins hs hV k)).inter (MeasurableSet.const _)

end OracleCount.GridCone
