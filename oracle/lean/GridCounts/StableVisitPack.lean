module
public import GridCounts.StableVisitCover
public import GridCounts.StableBridgeClip
import Mathlib.Tactic

/-! # Packing knots with no nearby optimal knot

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Group far knots by their occupied cell. All outgoing durations except
the last fit inside one cell. Pay one clipped credit for the last,
then cover the discarded fractions by the total clipping loss.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def farVisitAt (u L D v : ℝ) (W : ℝ → ℝ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => ∃ x j, Route (latticeSites 0 u) 0 L x j ∧
    BestPath (latticeSites 0 u) (fee W id v) x j ∧ ∀ s ≤ j, 3*D < |y i-x s|

def farVisitKnots (u L D : ℝ) (W : ℝ → ℝ) (y : ℕ → ℝ) (m : ℕ) :=
  farVisitAt u L D 0 W y m

variable {u L D d t v : ℝ} {W : ℝ → ℝ} {y : ℕ → ℝ} {m i : ℕ}

theorem Route.farVisitAt_cell (hy : Route (latticeSites 0 u) 0 L y m)
    (hD : 0 < D) (hi : i ∈ farVisitAt u L D v W y m) :
    ⌊y i/D⌋₊ ∈ (occupiedCells D y m).filter (deepVisitAt u L D v W) := by
  obtain ⟨him,x,j,hx,hb,hfar⟩ := mem_filter.mp hi
  have hi' := (mem_range.mp him).le
  have hc : y i < x j := (hy.mono (mem_range.mp him).le (le_refl m) (mem_range.mp him)).trans_eq
    (hy.right.trans hx.right.symm)
  have he : ∃ k, y i < x k := ⟨j,hc⟩
  have hj := Nat.find_min' he hc
  have hk := Nat.find_spec he
  generalize hf : Nat.find he = k at hj hk
  cases k with
  | zero => exact (hk.not_ge (hx.left.trans_le (hy.site hi').2.1)).elim
  | succ s =>
    have hl : x s ≤ y i := le_of_not_gt (Nat.find_min he (show s < Nat.find he by omega))
    have h₁ := hfar s (Nat.le_of_succ_le hj)
    have h₂ := hfar (s+1) hj
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h₁
    rw [abs_of_neg (sub_neg.mpr hk)] at h₂
    have hm := (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg (hy.site hi').2.1 hD.le))
    have hn := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (y i/D))
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi')),
      x,j,hx,hb,s,hj,?_,?_⟩
    · linarith only [hn,h₁,hD]
    linarith only [hm,h₂]

theorem Route.farVisit_cell (hy : Route (latticeSites 0 u) 0 L y m)
    (hD : 0 < D) (hi : i ∈ farVisitKnots u L D W y m) :
    ⌊y i/D⌋₊ ∈ (occupiedCells D y m).filter (deepVisitOpt u L D W) := by
  exact hy.farVisitAt_cell (v:=0) hD hi

private theorem Route.visit_credit (hy : Route (latticeSites 0 u) 0 L y m)
    (hD : 0 < D) (hd : 0 < d) (t : ℝ) (I : Finset ℕ) (a : ℕ)
    (hI : ∀ i ∈ I, i < m ∧ ⌊y i/D⌋₊ = a) :
    (∑ i ∈ I, min 1 ((y (i+1)-y i)*t^2/d)) ≤ 1 + D*t^2/d := by
  rcases I.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]; positivity
  let l := I.min' hne
  let r := I.max' hne
  have hl := I.min'_mem hne
  have hr := I.max'_mem hne
  have hlr : l ≤ r := I.min'_le _ hr
  have h₁ : (a:ℝ)*D ≤ y l := by
    rw [← (hI _ hl).2]
    exact (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg (hy.site (hI _ hl).1.le).2.1 hD.le))
  have h₂ : y r < ((a:ℝ)+1)*D := by
    rw [← (hI _ hr).2]
    exact (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one _)
  have hsub : I.erase r ⊆ Ico l r := by
    intro i hi
    obtain ⟨hne',hi⟩ := mem_erase.mp hi
    exact mem_Ico.mpr ⟨I.min'_le _ hi,lt_of_le_of_ne (I.le_max' _ hi) hne'⟩
  rw [← add_sum_erase _ _ hr]
  refine add_le_add (min_le_left _ _) ?_
  refine (sum_le_sum (fun i (_ : i ∈ I.erase r) =>
    min_le_right (1:ℝ) ((y (i+1)-y i)*t^2/d))).trans ?_
  rw [← sum_div,← sum_mul]
  have h₃ : (∑ i ∈ I.erase r, (y (i+1)-y i)) ≤ ∑ i ∈ Ico l r, (y (i+1)-y i) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => sub_nonneg.mpr
      (hy.inc i ((mem_Ico.mp hi).2.trans (hI _ hr).1)).le)
  rw [sum_Ico_sub y hlr] at h₃
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (∑ i ∈ I.erase r, (y (i+1)-y i)) ≤ D by linarith only [h₁,h₂,h₃]) (sq_nonneg _)) hd.le

theorem Route.visit_pack_of_cells (hy : Route (latticeSites 0 u) 0 L y m)
    (t : ℝ) (hD : 0 < D) (hd : 0 < d) {I C : Finset ℕ} (hi : I ⊆ range m)
    (hf : ∀ i ∈ I, ⌊y i/D⌋₊ ∈ C) :
    (I.card:ℝ) ≤ (m:ℝ) - bridgeClip t d y m + (1 + D*t^2/d)*C.card := by
  let f (i : ℕ) := min 1 ((y (i+1)-y i)*t^2/d)
  have hcredit : (∑ i ∈ I, f i) ≤ (1+D*t^2/d)*C.card := by
    rw [← sum_fiberwise_of_maps_to hf,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun a _ => hy.visit_credit hD hd t _ a ?_
    intro i hmem
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hmem
    exact ⟨mem_range.mp (hi h₁),h₂⟩
  have hgap : (∑ i ∈ I, (1-f i)) ≤ ∑ i ∈ range m, (1-f i) :=
    sum_le_sum_of_subset_of_nonneg hi
      (fun i _ _ => sub_nonneg.mpr (min_le_left _ _))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_range] at hgap
  change (I.card:ℝ) ≤ (m:ℝ) - (∑ i ∈ range m, f i) + (1+D*t^2/d)*C.card
  linarith only [hcredit,hgap]

theorem Route.visit_pack_at (hy : Route (latticeSites 0 u) 0 L y m)
    (W : ℝ → ℝ) (t v : ℝ) (hD : 0 < D) (hd : 0 < d) :
    ((farVisitAt u L D v W y m).card:ℝ) ≤ (m:ℝ) - bridgeClip t d y m +
      (1 + D*t^2/d)*(((occupiedCells D y m).filter (deepVisitAt u L D v W)).card:ℝ) := by
  exact hy.visit_pack_of_cells t hD hd (filter_subset _ _) fun _ h => hy.farVisitAt_cell hD h

theorem Route.visit_pack (hy : Route (latticeSites 0 u) 0 L y m)
    (W : ℝ → ℝ) (t : ℝ) (hD : 0 < D) (hd : 0 < d) :
    ((farVisitKnots u L D W y m).card:ℝ) ≤ (m:ℝ) - bridgeClip t d y m +
      (1 + D*t^2/d)*(((occupiedCells D y m).filter (deepVisitOpt u L D W)).card:ℝ) := by
  exact hy.visit_pack_at W t 0 hD hd

end OracleCount.GridCone
