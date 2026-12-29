module
public import GridCounts.StableSideStep
public import GridCounts.StableMarkRare
import Mathlib.Tactic

/-! # Many bins with an interior point near the chord

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the bridge gain in place of a small-turn gain. The rest of the
width summation is identical. Only the first bin is left untested.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


open Finset

variable {t u a B K ε : ℝ} {k j : ℕ} {x y : ℕ → ℝ} {P : Finset ℕ}

def sideTest (u B t a K ε : ℝ) (j : ℕ) (x : ℕ → ℝ) (P : Finset ℕ) (p : Path × Path) : Prop :=
  markBudget t x j ≤ K*t ∧ ε*t ≤ (P.card:ℝ) ∧
  linePath p ∈ sidePrefix u (B/t^2) (a/(8*√B)/t^4) x (markBound t a ∅ x) P (j-1)

theorem side_cost (ht : 0 < t) (hu : 0 < u) (hut : u*t^5 = 1)
    (hB : 0 < B) (hε : 0 < ε) (hK : 0 < K) (ha : a = markCut K ε)
    (hj : 1 ≤ j) (hx : ∀ i < j, x i < x (i+1)) (hp : P ⊆ range (j-1)) :
    lineLaw.real {p | sideTest u B t a K ε j x P p} ≤
      t^3 * exp (-12*K*t-t) * ∏ i ∈ range j, markBoost t a (markWidth t x i) := by
  have ha' : 0 < a := ha.symm ▸ exp_pos _
  by_cases h : ∃ p, sideTest u B t a K ε j x P p
  · obtain ⟨p,hk,hm,_⟩ := h
    have hs (i : ℕ) (hi : i < j-1) : 0 ≤ markBound t a ∅ x i :=
      (markBound_pos ht ha' (hx i (by omega)) (hx (i+1) (by omega))).le
    refine le_trans (measureReal_mono (fun _ h => h.2.2)) ((side_product ht hu hut ha' hB hx hs hp).trans ?_)
    have hn := markBound_prod ht ha' hj hx (empty_subset (range (j-1)))
    rw [Finset.card_empty,pow_zero,mul_one] at hn
    refine (mul_le_mul_of_nonneg_right hn (pow_nonneg ha'.le P.card)).trans ?_
    rw [mul_right_comm (t^3 * 10^j)]
    exact mark_mass_bound ht hε hK ha hx hk
      (P:=P) (hm.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))
  · rw [show {p | sideTest u B t a K ε j x P p} = ∅ from
      eq_empty_iff_forall_notMem.mpr (not_exists.mp h),measureReal_empty]
    exact mul_nonneg (by positivity) (prod_nonneg fun i hi =>
      (markBoost_pos ht ha' (markWidth_pos ht (hx i (mem_range.mp hi)))).le)

def sideEvent (u B t a K ε : ℝ) (k j : ℕ) := {p | ∃ x,
  Route (latticeSites 0 u) 0 (u*k) x j ∧ ∃ P ⊆ range (j-1), sideTest u B t a K ε j x P p}

private theorem side_congr (h : ∀ i ≤ j, x i = y i) (P : Finset ℕ) (p : Path × Path)
    (he : sideTest u B t a K ε j x P p) : sideTest u B t a K ε j y P p := by
  have hw (i : ℕ) (hi : i < j) : markWidth t y i = markWidth t x i := by
    unfold markWidth
    rw [h i hi.le,h (i+1) hi]
  have hb : markBudget t y j = markBudget t x j := by
    unfold markBudget
    congr 1
    exact sum_congr rfl fun i hi => by rw [hw i (mem_range.mp hi)]
  refine ⟨hb.trans_le he.1,he.2.1,fun i hi => ?_⟩
  unfold markBound
  rw [hw i (by omega),hw (i+1) (by omega),← h i (by omega),
    ← h (i+1) (by omega),← h (i+2) (by omega)]
  exact he.2.2 i hi

theorem side_event (hu : 0 < u) (ht : 0 < t) (hut : u*t^5 = 1)
    (hB : 0 < B) (hε : 0 < ε) (hK : 0 < K) (ha : a = markCut K ε)
    (hj : 1 ≤ j) (hjk : (j:ℝ) ≤ K*t) (k : ℕ) :
    lineLaw.real (sideEvent u B t a K ε k j) ≤ t^3 * exp (-t) := by
  have ha' : 0 < a := ha.symm ▸ exp_pos _
  let A := t^3 * exp (-12*K*t-t)
  have hA : 0 ≤ A := by unfold A; positivity
  refine (mark_union (E:=sideTest u B t a K ε j) hu ht hut ha' hA
    (fun _ _ hxy P _ p => side_congr hxy P p)
    (fun _ _ hx _ hp => side_cost ht hu hut hB hε hK ha hj hx hp)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mark_pow le_rfl (by norm_num) j) hA).trans ?_
  unfold A
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [mul_pos hK ht])) (by positivity)

end OracleCount.GridCone
