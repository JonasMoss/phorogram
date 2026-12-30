module
public import GridCounts.StableVisitLogSplit
public import GridCounts.StableVisitBitSplit
public import GridCounts.StableVisitBitCoupling
import Mathlib.Tactic

/-! # The cost of a conditional mask average

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Subtract four times the log of the reciprocal density. Separating
the first bit then leaves a binary entropy loss.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι : Type*} [Fintype ι]

def visitSlack (A : Finset (ι → Bool)) (F : (ι → Bool) → ℝ) :=
  visitAvg A F - 4*visitLogCost (Fintype.card ι) A.card

def visitBitProb (A : Finset (Option ι → Bool)) :=
  ((visitSlice A true).card:ℝ)/A.card

variable {A : Finset (Option ι → Bool)}

theorem visit_bit_prob (ha : A.Nonempty) :
    0 ≤ visitBitProb A ∧ visitBitProb A ≤ 1 ∧
    ∀ b : Bool, 0 < (if b then visitBitProb A else 1-visitBitProb A) →
      (visitSlice A b).Nonempty := by
  unfold visitBitProb
  have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have he : ((visitSlice A true).card:ℝ) + (visitSlice A false).card = A.card := by
    exact_mod_cast visit_slice_card A
  refine ⟨by positivity,(div_le_one hp).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (visitSlice A false).card]),?_⟩
  intro b hb
  apply card_pos.mp
  apply Nat.cast_pos (α:=ℝ) |>.mp
  cases b
  · simp only [Bool.false_eq_true,ite_false,sub_pos,div_lt_one hp] at hb
    linarith only [hb,he]
  simp only [ite_true] at hb
  simpa using (lt_div_iff₀ hp).mp hb

theorem visit_slack_split (ha : A.Nonempty) (F : (Option ι → Bool) → ℝ) :
    let p := visitBitProb A
    let E := (Equiv.piOptionEquivProd (β:=fun _ : Option ι => Bool)).symm
    let H := fun b => visitSlack (visitSlice A b) (fun f => F (E (b,f)))
    visitSlack A F = p*H true + (1-p)*H false - 4*visitBitLoss p := by
  have he : ((visitSlice A true).card:ℝ) + (visitSlice A false).card = A.card := by
    exact_mod_cast visit_slice_card A
  have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have ht := visit_log_split (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp he (Fintype.card ι)
  dsimp only [visitSlack,visitBitProb]
  rw [visit_slice_avg ha F,Fintype.card_option,ht]
  ring

theorem visit_slack_charge (A : Finset (ι → Bool)) (F W : (ι → Bool) → ℝ) (b c : Bool) :
    visitSlack A F + (visitAvg A W)^2 - (if b = c then 0 else visitAvg A W) ≤
      visitSlack A (fun f => F f + (W f)^2 - (if b = c then 0 else W f)) := by
  have h := visitAvg_sq A W
  unfold visitSlack visitAvg at *
  split_ifs <;> simp only [sum_add_distrib,sum_sub_distrib,add_div,sub_div,sub_zero] <;>
    linarith only [h]

end OracleCount.GridCone
