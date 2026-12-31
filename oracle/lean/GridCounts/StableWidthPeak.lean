module
public import GridCounts.JumpPath
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # A measurable maximum of the long-bin count

For oracle/notes/ratio-one-general.md §8, zero-price stability.
Index routes by their finite edge sets. The maximum includes every
route costing at most 1/4 above the single bin. This larger family
simplifies the transfer between probability spaces.
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


variable {S : Set ℝ} {x : ℕ → ℝ} {j : ℕ} {L b B : ℝ} {W W' : ℝ → ℝ}

def widthScore (L b : ℝ) (W : ℝ → ℝ) (e : Finset (ℝ × ℝ)) : ℕ :=
  if ∑ p ∈ e, fee W id 0 p.1 p.2 ≤ fee W id 0 0 L + 1/4 then
    (e.filter fun p => b < p.2-p.1).card else 0

def widthPeak (hs : (S ∩ Icc 0 L).Finite) (b : ℝ) (W : ℝ → ℝ) : ℝ :=
  ((edgeFamily_finite hs (fun _ _ => True)).toFinset.sup (widthScore L b W) : ℕ)

private theorem Route.width_score (hx : Route S 0 L x j) (b : ℝ) (W : ℝ → ℝ) :
    widthScore L b W (routeEdges x j) =
      if pathCost (fee W id 0) x 0 j ≤ fee W id 0 0 L + 1/4 then
        (longBins x j b).card else 0 := by
  unfold widthScore
  rw [hx.sum_edges]
  congr 1
  rw [routeEdges,Finset.filter_image,Finset.card_image_of_injOn,← Finset.range_eq_Ico]
  · rfl
  · intro i hi k hk he
    exact hx.mono.injOn (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2.le
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2.le (congrArg Prod.fst he)

theorem widthPeak_nonneg (hs : (S ∩ Icc 0 L).Finite) (b : ℝ) (W : ℝ → ℝ) :
    0 ≤ widthPeak hs b W := Nat.cast_nonneg _

theorem widthPeak_le (hs : (S ∩ Icc 0 L).Finite) (hB : 0 ≤ B)
    (h : ∀ ⦃x j⦄, Route S 0 L x j → pathCost (fee W id 0) x 0 j ≤ fee W id 0 0 L + 1/4 →
      ((longBins x j b).card : ℝ) ≤ B) : widthPeak hs b W ≤ B := by
  apply (Nat.le_floor_iff hB).mp
  apply Finset.sup_le
  intro e he
  obtain ⟨x,j,hx,_,rfl⟩ := (edgeFamily_finite hs (fun _ _ => True)).mem_toFinset.mp he
  rw [hx.width_score]
  split_ifs with hc
  · exact Nat.le_floor (h hx hc)
  · exact Nat.zero_le _

theorem le_widthPeak (hs : (S ∩ Icc 0 L).Finite) (hx : Route S 0 L x j)
    (hc : pathCost (fee W id 0) x 0 j ≤ fee W id 0 0 L + 1/4) (b : ℝ) :
    ((longBins x j b).card : ℝ) ≤ widthPeak hs b W := by
  have h := Finset.le_sup (f := widthScore L b W)
    ((edgeFamily_finite hs (fun _ _ => True)).mem_toFinset.mpr ⟨x,j,hx,trivial,rfl⟩)
  rw [hx.width_score,ite_eq_left hc] at h
  exact Nat.cast_le.mpr h

theorem turnNear.le_widthPeak (hs : (S ∩ Icc 0 L).Finite) (hL : 0 < L)
    (hx : turnNear S 0 L (1/4) W x j) (b : ℝ) :
    ((longBins x j b).card : ℝ) ≤ widthPeak hs b W := by
  apply GridCone.le_widthPeak hs hx.1 _ b
  refine hx.2.trans (add_le_add_left ((hx.1.minimum trivial hs _).2 ?_) _)
  let y (i : ℕ) := if i = 0 then 0 else L
  have hy : Route S 0 L y 1 := by
    refine ⟨rfl,by simp [y],?_,?_⟩
    · intro i _
      unfold y
      split
      · exact hx.1.left ▸ hx.1.mem 0 (Nat.zero_le _)
      · exact hx.1.right ▸ hx.1.mem j le_rfl
    · intro i hi
      simp [y,show i = 0 by omega,hL]
  exact mem_routeCosts.mpr ⟨y,1,hy,trivial,by rw [show pathCost _ y 0 1 = _ from
    pathCost_single _ y 0,hy.left,hy.right]⟩

theorem widthPeak_measurable (hs : (S ∩ Icc 0 L).Finite) (b : ℝ) :
    Measurable (widthPeak hs b) := by
  have aux (E : Finset (Finset (ℝ × ℝ))) :
      Measurable (fun W => E.sup (widthScore L b W)) := by
    induction E using Finset.induction_on with
    | empty => simp
    | @insert e E he ih =>
      simp only [Finset.sup_insert]
      refine Measurable.max ?_ ih
      have hm : MeasurableSet {W : ℝ → ℝ | ∑ p ∈ e, fee W id 0 p.1 p.2 ≤
          fee W id 0 0 L + 1/4} := by
        unfold fee energy
        exact measurableSet_le (Finset.measurable_sum _ fun _ _ => by fun_prop) (by fun_prop)
      exact Measurable.ite hm measurable_const measurable_const
  exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (aux (edgeFamily_finite hs (fun _ _ => True)).toFinset)

theorem widthPeak_congr (hs : (S ∩ Icc 0 L).Finite) (b : ℝ) {c : ℝ}
    (he : ∀ a ∈ S ∩ Icc 0 L, W' a = W a + c) : widthPeak hs b W' = widthPeak hs b W := by
  have hc (a) (ha : a ∈ S ∩ Icc 0 L) (t) (ht : t ∈ S ∩ Icc 0 L) :
      fee W' id 0 a t = fee W id 0 a t := by
    simp only [fee,energy,he a ha,he t ht,add_sub_add_right_eq_sub]
  unfold widthPeak
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply Finset.sup_congr rfl
  intro e he'
  obtain ⟨x,j,hx,_,rfl⟩ := (edgeFamily_finite hs (fun _ _ => True)).mem_toFinset.mp he'
  have h₀ : 0 ∈ S ∩ Icc 0 L := hx.left ▸ hx.site (Nat.zero_le _)
  have h₁ : L ∈ S ∩ Icc 0 L := hx.right ▸ hx.site le_rfl
  rw [hx.width_score,hx.width_score,hc _ h₀ _ h₁,hx.cost_eq (fun a ha t ht _ => hc a ha t ht)]

end OracleCount.GridCone
