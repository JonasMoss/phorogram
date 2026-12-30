module
public import GridCounts.StableMarkRare
import Mathlib.Tactic

/-! # A route union bound for tests using both sides of each bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A fixed route and set of marked bins can use a joint test, for instance
a menu of centers chosen from the exterior. Its probability bound need
only hold above the threshold on the number of marks. This allows the
cost of selecting from a menu to be absorbed in the bound per mark.
-/

open Real Set MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

abbrev VisitExteriorTest := ℕ → (ℕ → ℝ) → Finset ℕ → Path × Path → Prop

def visitExteriorEvent (k : ℕ) (u t K ε : ℝ) (Q : VisitExteriorTest) : Set (Path × Path) :=
  {p | ∃ j x, Route (latticeSites 0 u) 0 (u*k) x j ∧ ∃ P ⊆ range (j-1),
    markBudget t x j ≤ K*t ∧ ε*t ≤ (P.card:ℝ) ∧ Q j x P p ∧
      ∀ i < j-1, |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| ≤
        markBound t (markCut K ε) ∅ x i}

variable {K ε : ℝ}

theorem visit_exterior_rare (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      let t := (1/u)^((1:ℝ)/5)
      let a := markCut K ε
      ∀ Q : VisitExteriorTest,
      (∀ j (x y : ℕ → ℝ), (∀ i ≤ j, x i = y i) → ∀ P ⊆ range (j-1),
        ∀ p, Q j x P p → Q j y P p) →
      (∀ j (x : ℕ → ℝ), x 0 = 0 → (∀ i < j, x i < x (i+1)) →
        ∀ P ⊆ range (j-1), ε*t ≤ (P.card:ℝ) →
        lineLaw.real {p | Q j x P p ∧ ∀ i < j-1,
          |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| ≤ markBound t a ∅ x i} ≤
          (∏ i ∈ range (j-1), 2*markBound t a ∅ x i*√(x (i+2)-x (i+1))) * a^P.card) →
      lineLaw.real (visitExteriorEvent k u t K ε Q) ≤ exp (-((1/2)*t)) := by
  have hn := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (stable_large_scale.const_mul_atTop (by norm_num : 0 < (1:ℝ)/2))).const_mul (16*K)
  rw [mul_zero] at hn
  filter_upwards [self_mem_nhdsWithin,hn.eventually (ge_mem_nhds one_pos)] with u hu hq' k hk t a Q hc hQ
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 < a := exp_pos _
  have hut := (jump_units hu (show t = _ from rfl)).1
  let I := Finset.Icc 1 ⌊K*t⌋₊
  let E (j : ℕ) (x : ℕ → ℝ) (P : Finset ℕ) (p : Path × Path) :=
    markBudget t x j ≤ K*t ∧ ε*t ≤ (P.card:ℝ) ∧ Q j x P p ∧
    ∀ i < j-1, |edgeTurn (linePath p) (x i) (x (i+1)) (x (i+2))| ≤ markBound t a ∅ x i
  let F (j : ℕ) := {p | ∃ x, Route (latticeSites 0 u) 0 (u*k) x j ∧
    ∃ P ⊆ range (j-1), E j x P p}
  have hs : visitExteriorEvent k u t K ε Q ⊆ ⋃ j ∈ I, F j := by
    rintro p ⟨j,x,hx,P,hP,h⟩
    have hj : 1 ≤ j := by
      by_contra! he
      have hz : u*k = 0 := hx.right.symm.trans (by rw [show j = 0 by omega,hx.left])
      exact (show 0 < u*k by positivity).ne' hz
    have hjI : j ∈ I := Finset.mem_Icc.mpr ⟨hj,(Nat.le_floor_iff (by positivity)).mpr
      ((markBudget_ge ht hx.inc).trans h.1)⟩
    exact mem_biUnion hjI ⟨x,hx,P,hP,h⟩
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le I F).trans ?_)
  have hF (j : ℕ) (hj : j ∈ I) : lineLaw.real (F j) ≤ t^3*exp (-t) := by
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
    have hjk := (Nat.le_floor_iff (show 0 ≤ K*t by positivity)).mp hj'
    let A := t^3 * exp (-12*K*t-t)
    have hA : 0 ≤ A := by unfold A; positivity
    refine (mark_union (E:=E j) hu ht hut ha hA ?_ ?_).trans ?_
    · intro x y h P hP p he
      have hw (i : ℕ) (hi : i < j) : markWidth t y i = markWidth t x i := by
        unfold markWidth
        rw [h i hi.le,h (i+1) hi]
      have hb : markBudget t y j = markBudget t x j := by
        unfold markBudget
        congr 1
        exact sum_congr rfl fun i hi => by rw [hw i (mem_range.mp hi)]
      refine ⟨hb.trans_le he.1,he.2.1,hc j x y h P hP p he.2.2.1,fun i hi => ?_⟩
      unfold markBound
      rw [hw i (by omega),hw (i+1) (by omega),← h i (by omega),
        ← h (i+1) (by omega),← h (i+2) (by omega)]
      exact he.2.2.2 i hi
    · intro x h₀ hx P hP
      by_cases h : ∃ p, E j x P p
      · obtain ⟨p,hb,hm,_⟩ := h
        refine le_trans (measureReal_mono (fun _ h => h.2.2)) ((hQ j x h₀ hx P hP hm).trans ?_)
        have hp := markBound_prod ht ha hj hx (empty_subset (range (j-1)))
        rw [Finset.card_empty,pow_zero,mul_one] at hp
        refine (mul_le_mul_of_nonneg_right hp (pow_nonneg ha.le P.card)).trans ?_
        rw [mul_right_comm (t^3 * 10^j)]
        exact mark_mass_bound ht hε hK rfl hx hb
          (P:=P) (hm.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))
      rw [show {p | E j x P p} = ∅ from eq_empty_iff_forall_notMem.mpr (not_exists.mp h),
        measureReal_empty]
      exact mul_nonneg hA (prod_nonneg fun i hi =>
        (markBoost_pos ht ha (markWidth_pos ht (hx i (mem_range.mp hi)))).le)
    refine (mul_le_mul_of_nonneg_left (mark_pow le_rfl (by norm_num) j) hA).trans ?_
    unfold A
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [mul_pos hK ht])) (by positivity)
  refine (sum_le_sum hF).trans ?_
  rw [sum_const,nsmul_eq_mul,show I.card = ⌊K*t⌋₊ by simp [I,Nat.card_Icc]]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans ?_
  change 16*K*(((1/2)*t)^4*exp (-((1/2)*t))) ≤ 1 at hq'
  have h := mul_le_mul_of_nonneg_right hq' (exp_pos (-((1/2)*t))).le
  rw [one_mul] at h
  refine le_trans (le_of_eq ?_) h
  rw [mul_assoc (16*K),mul_assoc _ (exp _),← exp_add,show -(1/2*t) + -(1/2*t) = -t by ring]
  ring

end OracleCount.GridCone
