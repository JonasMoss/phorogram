module
public import Patterns.Empirical
public import Patterns.Third
import Mathlib.Tactic

/-! # The best pruning of a tree

A pruning of T keeps some cuts of T, and with each cut all cuts above it. `PTree.prune` finds the
least cost over all prunings by one pass from the leaves to the root. The cost of a bin is
arbitrary, and so is the menu. `best_pruning` is the case of the histogram loss of a sample. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Patterns

variable {ι : Type*} {S : ι → Pattern}

namespace PTree

/-- Compare one bin with the best prunings of the pieces. -/
def prune (d : ℝ → ℝ → ℝ) : PTree S → ℝ → ℝ → ℝ
  | .leaf, l, r => d l r
  | .node i c, l, r =>
      min (d l r) (∑ j, (c j).prune d ((S i).knot l r j) ((S i).knot l r (j+1)))

/-- What the best pruning saves over one bin. -/
def saving (d : ℝ → ℝ → ℝ) : PTree S → ℝ → ℝ → ℝ
  | .leaf, _, _ => 0
  | .node i c, l, r =>
      max 0 (d l r - ∑ j : Fin (S i).k, d ((S i).knot l r j) ((S i).knot l r (j+1)) +
        ∑ j, (c j).saving d ((S i).knot l r j) ((S i).knot l r (j+1)))

/-- **The pruning recursion.** `prune` is the least cost over all prunings of T. -/
theorem prune_least (d : ℝ → ℝ → ℝ) (T : PTree S) (l r : ℝ) :
    IsLeast {v | ∃ U : PTree S, U.Pre T ∧ v = U.fold d l r} (T.prune d l r) := by
  constructor
  · induction T generalizing l r with
    | leaf => exact ⟨.leaf,.leaf _,rfl⟩
    | node i c ih =>
      rcases min_choice (d l r)
        (∑ j, (c j).prune d ((S i).knot l r j) ((S i).knot l r (j+1))) with h|h
      · exact ⟨.leaf,.leaf _,h⟩
      · choose U hU hv using fun j => ih j ((S i).knot l r j) ((S i).knot l r (j+1))
        exact ⟨.node i U,.node i hU,h.trans (Finset.sum_congr rfl fun j _ => hv j)⟩
  · rintro _ ⟨U,hU,rfl⟩
    induction hU generalizing l r with
    | leaf T => cases T with
      | leaf => exact le_rfl
      | node i c => exact min_le_left _ _
    | node i _ ih => exact (min_le_right _ _).trans (Finset.sum_le_sum fun j _ => ih j _ _)

/-- The same recursion in terms of the gain of each cut. -/
theorem prune_saving (d : ℝ → ℝ → ℝ) (T : PTree S) (l r : ℝ) :
    T.prune d l r = d l r - T.saving d l r := by
  induction T generalizing l r with
  | leaf => simp [prune,saving]
  | node i c ih =>
    simp only [prune,saving,ih,Finset.sum_sub_distrib]
    rw [← sub_eq_zero,min_def,max_def]
    split_ifs <;> linarith

/-- **The recursion over all trees.** The least cost over all trees of the menu is the smaller of
one bin and the best first cut. -/
theorem best_first [Nonempty ι] {d : ℝ → ℝ → ℝ} (hd : ∀ x y, x < y → 0 ≤ d x y) {l r : ℝ}
    (h : l < r) : (⨅ T : PTree S, T.fold d l r) = min (d l r)
      (⨅ i, ∑ j : Fin (S i).k,
        ⨅ T : PTree S, T.fold d ((S i).knot l r j) ((S i).knot l r (j+1))) := by
  have pos (T : PTree S) {x y : ℝ} (hxy : x < y) : 0 ≤ T.fold d x y := by
    rw [T.fold_bins hxy]
    exact Finset.sum_nonneg fun e he => hd _ _ ((T.part hxy).proper e he).2.1
  have bdd {x y : ℝ} (hxy : x < y) : BddBelow (range fun T : PTree S => T.fold d x y) :=
    ⟨0,forall_mem_range.mpr fun T => pos T hxy⟩
  have bi : BddBelow (range fun i => ∑ j : Fin (S i).k,
      ⨅ T : PTree S, T.fold d ((S i).knot l r j) ((S i).knot l r (j+1))) :=
    ⟨0,forall_mem_range.mpr fun i => Finset.sum_nonneg fun j _ =>
      le_ciInf fun T => pos T ((S i).knot_lt h j)⟩
  apply le_antisymm
  · refine le_min (ciInf_le (bdd h) .leaf) (le_ciInf fun i => ?_)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hk : 0 < ((S i).k:ℝ) := Nat.cast_pos.mpr (S i).kpos
    choose c hc using fun j : Fin (S i).k => exists_lt_of_ciInf_lt
      (show (⨅ T : PTree S, T.fold d ((S i).knot l r j) ((S i).knot l r (j+1))) < _ from
        lt_add_of_pos_right _ (div_pos hε hk))
    refine (ciInf_le (bdd h) (.node i c)).trans
      ((Finset.sum_le_sum fun j _ => (hc j).le).trans_eq ?_)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hk.ne']
  · refine le_ciInf fun T => ?_
    cases T with
    | leaf => exact min_le_left _ _
    | node i c => exact (min_le_right _ _).trans ((ciInf_le bi i).trans
        (Finset.sum_le_sum fun j _ => ciInf_le (bdd ((S i).knot_lt h j)) (c j)))

end PTree

variable {n : ℕ} {f : ℝ → ℝ}

/-- The recursion returns the least integrated squared error over all histograms of the sample
whose partition is a pruning of T. The density f and the sample X are arbitrary. -/
theorem best_pruning (f : ℝ → ℝ) (X : Fin n → ℝ) (T : PTree S) :
    IsLeast {v | ∃ U : PTree S, U.Pre T ∧ v = lossOf f X (U.bins 0 1)}
      (T.prune (binLossOf f X) 0 1) := by
  have h := T.prune_least (binLossOf f X) 0 1
  simp only [PTree.fold_bins _ zero_lt_one] at h
  exact h

private theorem loss_expand (hf : Continuous f) (X : Fin n → ℝ) {l r : ℝ} :
    binLossOf f X l r = (∫ x in l..r, f x^2) - 2*sampleHeight X l r*(∫ x in l..r, f x)
      + sampleHeight X l r^2*(r-l) := by
  have e (x) : (f x-sampleHeight X l r)^2 =
      f x^2 - 2*sampleHeight X l r*f x + sampleHeight X l r^2 := by ring
  unfold binLossOf
  simp_rw [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  ring

/-- **The gain of one cut.** With the normalized contrast ψ of the two sides, it is
2 (Pₙψ) ⟨f,ψ⟩ − (Pₙψ)². Here Pₙψ and ⟨f,ψ⟩ are √(ab/(a+b)) times the difference of the
two sample heights and of the two means of f, where a and b are the lengths of the sides. -/
theorem cut_gain (hf : Continuous f) (X : Fin n → ℝ) {l x r : ℝ} (hl : l < x) (hr : x < r) :
    binLossOf f X l r - (binLossOf f X l x + binLossOf f X x r) =
      (x-l)*(r-x)/(r-l) * (2*(sampleHeight X l x - sampleHeight X x r) *
          ((∫ t in l..x, f t)/(x-l) - (∫ t in x..r, f t)/(r-x))
        - (sampleHeight X l x - sampleHeight X x r)^2) := by
  rw [loss_expand hf X,loss_expand hf X,loss_expand hf X]
  have hf2 : Continuous fun x => f x^2 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (hf2.intervalIntegrable _ _) (hf2.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := x)
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  simp only [sampleHeight,← sampleMass_split X hl.le hr.le]
  have h1 := sub_pos.mpr hl
  have h2 := sub_pos.mpr hr
  have h3 := sub_pos.mpr (hl.trans hr)
  have e : r-l = (x-l)+(r-x) := by ring
  rw [e] at h3 ⊢
  generalize x-l = a at *
  generalize r-x = b at *
  field_simp
  ring

private theorem line_int (l r : ℝ) : ∫ x in l..r, density x = (r-l)/2 + (r^2-l^2)/2 := by
  unfold density
  rw [intervalIntegral.integral_add (by simp) (by simp)]
  simp
  ring

private theorem line_sq : ∫ x in (0:ℝ)..1, density x^2 = 13/12 := by
  have e (x) : density x^2 = 1/4 + x + x^2 := by unfold density; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (by simp),intervalIntegral.integral_add (by simp) (by simp)]
  norm_num

/-- Example: density 1/2+x and three observations. One bin has loss 1/12 and the cut at 1/2 gains
1/18, so the best pruning of the tree with this one cut keeps the cut. -/
theorem prune_line : binLossOf density ![1/4,3/5,3/4] 0 1 = 1/12 ∧
    (PTree.node (S := Third.half) () fun _ => .leaf).prune
      (binLossOf density ![1/4,3/5,3/4]) 0 1 = 1/36 := by
  have hc : Continuous density := by unfold density; fun_prop
  have h := cut_gain hc ![1/4,3/5,3/4] (l := 0) (x := 1/2) (r := 1) (by norm_num) (by norm_num)
  have h0 := loss_expand hc ![1/4,3/5,3/4] (l := 0) (r := 1)
  have k1 : (Third.half ()).knot 0 1 1 = 1/2 := by
    have := (Third.half ()).cut_succ (0 : Fin 2)
    simp only [Fin.val_zero,zero_add,Pattern.cut_zero] at this
    rw [Pattern.knot,this]
    simp only [zero_add,sub_zero,mul_one]
    rfl
  have k0 := (Third.half ()).knot_zero (l := 0) (r := 1)
  have k2 : (Third.half ()).knot 0 1 2 = 1 := (Third.half ()).knot_top
  have m0 : sampleHeight ![(1:ℝ)/4,3/5,3/4] 0 1 = 1 := by
    rw [sampleHeight,sampleMass,Fin.sum_univ_three]
    norm_num [Matrix.cons_val_two]
  have m1 : sampleHeight ![(1:ℝ)/4,3/5,3/4] 0 (1/2) = 2/3 := by
    rw [sampleHeight,sampleMass,Fin.sum_univ_three]
    norm_num [Matrix.cons_val_two]
  have m2 : sampleHeight ![(1:ℝ)/4,3/5,3/4] (1/2) 1 = 4/3 := by
    rw [sampleHeight,sampleMass,Fin.sum_univ_three]
    norm_num [Matrix.cons_val_two]
  rw [line_sq,line_int,m0] at h0
  rw [line_int,line_int,m1,m2] at h
  have a : binLossOf density ![1/4,3/5,3/4] 0 1 = 1/12 := by rw [h0]; norm_num
  have b : binLossOf density ![1/4,3/5,3/4] 0 (1/2) +
      binLossOf density ![1/4,3/5,3/4] (1/2) 1 = 1/36 := by
    rw [a] at h
    norm_num at h ⊢
    linarith
  refine ⟨a,?_⟩
  have e : (PTree.node (S := Third.half) () fun _ => .leaf).prune
      (binLossOf density ![1/4,3/5,3/4]) 0 1 =
      min (binLossOf density ![1/4,3/5,3/4] 0 1) (∑ j : Fin 2,
        binLossOf density ![1/4,3/5,3/4] ((Third.half ()).knot 0 1 j)
          ((Third.half ()).knot 0 1 (j+1))) := rfl
  rw [e,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,zero_add,one_add_one_eq_two,k0,k1,k2]
  rw [a,b]
  norm_num

end OracleCount.Patterns
