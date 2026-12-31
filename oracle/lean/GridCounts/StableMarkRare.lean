module
public import GridCounts.StableMarkCost
public import GridCounts.StableMarkUnion
public import GridCounts.StableScale
import Mathlib.Tactic

/-! # Uniform marking bound across paths and bin counts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The signed optimum can be taken on any subset of the lattice,
including the sites of a candidate path before pruning. First pay for the choice of widths
and marked indices at fixed count, then take a union over the counts permitted by the budget.
On marked indices the target turn may be any prescribed multiple
of half the combined width. On all other indices retain the bound
from deletion in the signed optimum.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

open Finset

variable {t u a K ε : ℝ} {k j : ℕ} {x y : ℕ → ℝ}

def markCenteredTest (σ t a K ε : ℝ) (j : ℕ) (x : ℕ → ℝ) (P : Finset ℕ) (p : Path × Path) : Prop :=
  markBudget t x j ≤ K*t ∧ ε*t ≤ ((P.card + (markTiny t a x j).card:ℕ):ℝ) ∧
  ∀ i < j-1, |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2)) -
    (if i ∈ P then σ*(x (i+2)-x i)/2 else 0)| ≤ markBound t a P x i

def markCenteredEvent (σ t u a K ε : ℝ) (k j : ℕ) := {p | ∃ x,
  Route (latticeSites 0 u) 0 (u*k) x j ∧ ∃ P ⊆ range (j-1), markCenteredTest σ t a K ε j x P p}

private theorem mark_congr {σ : ℝ} (h : ∀ i ≤ j, x i = y i) (P : Finset ℕ) (p : Path × Path)
    (he : markCenteredTest σ t a K ε j x P p) : markCenteredTest σ t a K ε j y P p := by
  have hw (i : ℕ) (hi : i < j) : markWidth t y i = markWidth t x i := by
    unfold markWidth
    rw [h i hi.le,h (i+1) hi]
  have hb : markBudget t y j = markBudget t x j := by
    unfold markBudget
    congr 1
    exact sum_congr rfl fun i hi => by rw [hw i (mem_range.mp hi)]
  have hm : markTiny t a y j = markTiny t a x j :=
    filter_congr fun i hi => by rw [hw i (mem_range.mp hi)]
  unfold markCenteredTest
  rw [hb,hm]
  refine ⟨he.1,he.2.1,fun i hi => ?_⟩
  have hi' := he.2.2 i hi
  unfold markBound at *
  rw [hw i (by omega),hw (i+1) (by omega),← h i (by omega),
    ← h (i+1) (by omega),← h (i+2) (by omega)]
  exact hi'

theorem mark_centered_event (σ : ℝ) (hu : 0 < u) (ht : 0 < t) (hut : u*t^5 = 1) (hε : 0 < ε)
    (hK : 0 < K) (ha : a = markCut K ε) (hj : 1 ≤ j) (hjk : (j:ℝ) ≤ K*t) (k : ℕ) :
    lineLaw.real (markCenteredEvent σ t u a K ε k j) ≤ t^3 * exp (-t) := by
  have ha' : 0 < a := ha.symm ▸ exp_pos _
  let A := t^3 * exp (-12*K*t-t)
  have hA : 0 ≤ A := by unfold A; positivity
  have h (x : ℕ → ℝ) (_ : x 0 = 0) (hx : ∀ i < j, x i < x (i+1))
      (P : Finset ℕ) (hp : P ⊆ range (j-1)) :
      lineLaw.real {p | markCenteredTest σ t a K ε j x P p} ≤
        A * ∏ i ∈ range j, markBoost t a (markWidth t x i) := by
    by_cases h : ∃ p, markCenteredTest σ t a K ε j x P p
    · obtain ⟨p,he⟩ := h
      refine le_trans ?_ (mark_cost_centered (fun i => if i ∈ P then σ*(x (i+2)-x i)/2 else 0)
        ht hε hK ha hj hx hp he.1 he.2.1)
      exact measureReal_mono (fun _ hh => hh.2.2)
    · rw [show {p | markCenteredTest σ t a K ε j x P p} = ∅ from eq_empty_iff_forall_notMem.mpr (not_exists.mp h),
        measureReal_empty]
      exact mul_nonneg hA (prod_nonneg fun i hi =>
        (markBoost_pos ht ha' (markWidth_pos ht (hx i (mem_range.mp hi)))).le)
  refine (mark_union (E:=markCenteredTest σ t a K ε j) hu ht hut ha' hA
    (fun _ _ hxy P _ p => mark_congr hxy P p) h).trans ?_
  refine (mul_le_mul_of_nonneg_left (mark_pow le_rfl (by norm_num) j) hA).trans ?_
  unfold A
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [mul_pos hK ht])) (by positivity)

def markTest (t a K ε : ℝ) (j : ℕ) (x : ℕ → ℝ) (P : Finset ℕ) (p : Path × Path) : Prop :=
  markBudget t x j ≤ K*t ∧ ε*t ≤ ((P.card + (markTiny t a x j).card:ℕ):ℝ) ∧
  ∀ i < j-1, |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| ≤ markBound t a P x i

def markEvent (t u a K ε : ℝ) (k j : ℕ) := {p | ∃ x,
  Route (latticeSites 0 u) 0 (u*k) x j ∧ ∃ P ⊆ range (j-1), markTest t a K ε j x P p}

theorem mark_event (hu : 0 < u) (ht : 0 < t) (hut : u*t^5 = 1) (hε : 0 < ε)
    (hK : 0 < K) (ha : a = markCut K ε) (hj : 1 ≤ j) (hjk : (j:ℝ) ≤ K*t) (k : ℕ) :
    lineLaw.real (markEvent t u a K ε k j) ≤ t^3 * exp (-t) := by
  simpa only [markCenteredEvent,markCenteredTest,markEvent,markTest,zero_mul,zero_div,ite_self,
    sub_zero] using mark_centered_event 0 hu ht hut hε hK ha hj hjk k

def markCentered (W : ℝ → ℝ) (t a σ : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (range (j-1)).filter fun i => |edgeTurn W (x i) (x (i+1)) (x (i+2)) - σ*(x (i+2)-x i)/2| ≤ a/t^2

theorem mark_centered_rare (σ : ℝ) (hK : 0 < K) (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    let a := markCut K ε
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃β : ℝ⦄ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, |β| ≤ 1 → Route S 0 (u*k) x j →
        ∀ ⦃T : Set ℝ⦄, BestPath T (fee (linePath p) id (linePrice u β)) x j → markBudget t x j ≤ K*t →
        (((markCentered (linePath p) t a σ x j).card+(markTiny t a x j).card:ℕ):ℝ) < ε*t := by
  intro a
  have hn : Tendsto (fun t : ℝ => K*(t^4*exp (-t))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul K
  filter_upwards [self_mem_nhdsWithin,stable_large_scale.eventually (hn.eventually
    (ge_mem_nhds hq))] with u hu hq' k hk
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  have ht : 0 < t := by unfold t; positivity
  have hut := (jump_units hu (show t = _ from rfl)).1
  let I := Finset.Icc 1 ⌊K*t⌋₊
  let F := markCenteredEvent σ t u a K ε k
  refine ⟨⋃ i ∈ I, F i,?_,?_⟩
  · refine (measureReal_biUnion_finset_le I F).trans ?_
    have h (i : ℕ) (hi : i ∈ I) : lineLaw.real (F i) ≤ t^3*exp (-t) := by
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
      exact mark_centered_event σ hu ht hut hε hK rfl hl (Nat.le_floor_iff (by positivity) |>.mp hr) k
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul,show I.card = ⌊K*t⌋₊ by simp [I,Nat.card_Icc]]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans ?_
    convert hq' using 1
    unfold t
    ring
  · intro p hp β x j hβ hx T hb hbudget
    by_contra! hn
    have hj : 1 ≤ j := by
      by_contra! he
      have hz : u*k = 0 := hx.right.symm.trans (by rw [show j = 0 by omega,hx.left])
      exact (show 0 < u*k by positivity).ne' hz
    have hjI : j ∈ I := Finset.mem_Icc.mpr ⟨hj,(Nat.le_floor_iff (by positivity)).mpr
      ((markBudget_ge ht hx.inc).trans hbudget)⟩
    let P := markCentered (linePath p) t a σ x j
    exact hp (mem_biUnion hjI ⟨x,hx,P,filter_subset _ _,hbudget,hn,fun i hi =>
      markBound_turn_centered (fun i => σ*(x (i+2)-x i)/2) hb ht hu hut hβ
        (fun _ hm => (mem_filter.mp hm).2) i (mem_range.mpr hi)⟩)

def markFlat (W : ℝ → ℝ) (t a : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (range (j-1)).filter fun i => |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ a/t^2

theorem mark_rare (hK : 0 < K) (hε : 0 < ε) {q : ℝ} (hq : 0 < q) :
    let a := markCut K ε
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃β : ℝ⦄ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, |β| ≤ 1 → Route S 0 (u*k) x j →
        ∀ ⦃T : Set ℝ⦄, BestPath T (fee (linePath p) id (linePrice u β)) x j → markBudget t x j ≤ K*t →
        (((markFlat (linePath p) t a x j).card+(markTiny t a x j).card:ℕ):ℝ) < ε*t := by
  simpa only [markCentered,markFlat,zero_mul,zero_div,sub_zero] using
    mark_centered_rare 0 hK hε hq

end OracleCount.GridCone
