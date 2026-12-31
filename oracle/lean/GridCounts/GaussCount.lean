module
public import GridCounts.WindowCounts
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # Measurable selection of the smallest optimal bin count

For oracle/notes/ratio-one-general.md, §5, Step 2, (5.3). A tied
minimum is allowed. For each length we compare only countably many
cost functions, since a path uses only a finite prefix of grid points.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- A partition with n bins has n + 1 knots, including both endpoints. -/
def leastBins (S : Set ℝ) (F : ℝ → ℝ → ℝ) (l r : ℝ) : ℕ :=
  sInf (optimalCounts S F l r) - 1

variable {S : Set ℝ} {l r : ℝ}

private theorem knot_count {F : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ} (hx : BestPath S F x n) :
    (x '' Iic n).ncard = n+1 := by
  have hm : StrictMonoOn x (Iic n) := fun _ _ _ hj hij => hx.mono hij hj
  rw [hm.injOn.ncard_image,ncard_Iic_nat]

theorem leastBins_attained (F : ℝ → ℝ → ℝ) (hl : l ∈ S) (hr : r ∈ S)
    (hlr : l < r) (hs : (S ∩ Icc l r).Finite) :
    ∃ x, x 0 = l ∧ x (leastBins S F l r) = r ∧ BestPath S F x (leastBins S F l r) := by
  obtain ⟨x,n,h₀,h₁,hx,he⟩ := (optimalCounts_attained F hl hr hlr hs).1
  rw [leastBins,← he,knot_count hx,Nat.add_sub_cancel]
  exact ⟨x,h₀,h₁,hx⟩

variable {α : Type*} {F : α → ℝ → ℝ → ℝ}

private def binCosts (S : Set ℝ) (F : α → ℝ → ℝ → ℝ) (l r : ℝ) (n : ℕ) : Set (α → ℝ) :=
  {g | ∃ x : ℕ → ℝ, x 0 = l ∧ x n = r ∧ (∀ i ≤ n, x i ∈ S) ∧
    (∀ i < n, x i < x (i+1)) ∧ g = fun z => pathCost (F z) x 0 n}

private theorem countable_binCosts (hS : S.Countable) (F : α → ℝ → ℝ → ℝ) (l r : ℝ) (n : ℕ) :
    (binCosts S F l r n).Countable := by
  let := hS.to_subtype
  let pad := fun (x : Fin (n+1) → S) (i : ℕ) =>
    if hi : i ≤ n then (x ⟨i,Nat.lt_succ_of_le hi⟩).val else 0
  refine (countable_range
    (fun (x : Fin (n+1) → S) z => pathCost (F z) (pad x) 0 n)).mono ?_
  rintro _ ⟨x,_,_,hm,_,rfl⟩
  let y := fun i : Fin (n+1) => (⟨x i,hm i (Nat.le_of_lt_succ i.isLt)⟩ : S)
  have he (i : ℕ) (hi : i ≤ n) : pad y i = x i := by simp [pad,y,hi]
  refine ⟨y,funext fun z => Finset.sum_congr rfl fun i hi => ?_⟩
  have h := (Finset.mem_Ico.mp hi).2
  rw [he i h.le,he (i+1) h]

private theorem optimal_count_iff (z : α) (k : ℕ) :
    k ∈ optimalCounts S (F z) l r ↔
      ∃ n, n+1 = k ∧ ∃ g : binCosts S F l r n,
        ∀ m, ∀ h : binCosts S F l r m, g.val z ≤ h.val z := by
  constructor
  · rintro ⟨x,n,h₀,h₁,hx,he⟩
    refine ⟨n,(knot_count hx).symm.trans he,⟨_,x,h₀,h₁,hx.mem,hx.inc,rfl⟩,?_⟩
    rintro m ⟨_,y,hy₀,hy₁,hm,hi,rfl⟩
    exact hx.best y m (hy₀.trans h₀.symm) (hy₁.trans h₁.symm) hm hi
  · rintro ⟨n,rfl,⟨_,x,h₀,h₁,hm,hi,rfl⟩,hb⟩
    have hx : BestPath S (F z) x n := by
      refine ⟨hm,hi,fun y m hy₀ hy₁ hym hyi => ?_⟩
      exact hb m ⟨_,y,hy₀.trans h₀,hy₁.trans h₁,hym,hyi,rfl⟩
    exact ⟨x,n,h₀,h₁,hx,knot_count hx⟩

theorem measurable_leastBins [MeasurableSpace α] (hf : ∀ a b, Measurable (fun z => F z a b))
    (hS : S.Countable) (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r) (hs : (S ∩ Icc l r).Finite) :
    Measurable fun z => leastBins S (F z) l r := by
  let (n : ℕ) := (countable_binCosts hS F l r n).to_subtype
  have hm {n : ℕ} (g : binCosts S F l r n) : Measurable g.val := by
    obtain ⟨g,x,_,_,_,_,rfl⟩ := g
    exact Finset.measurable_sum (Finset.Ico 0 n) fun i _ => hf (x i) (x (i+1))
  have he (k : ℕ) : MeasurableSet {z | k ∈ optimalCounts S (F z) l r} := by
    simp only [optimal_count_iff,ofPred_exists,ofPred_and,ofPred_forall]
    exact MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter
      (MeasurableSet.iUnion fun g => MeasurableSet.iInter fun m =>
        MeasurableSet.iInter fun h => measurableSet_le (hm g) (hm h))
  have hn (z : α) : (optimalCounts S (F z) l r).Nonempty :=
    ⟨_,(optimalCounts_attained _ hl hr hlr hs).1⟩
  have h : Measurable fun z => sInf (optimalCounts S (F z) l r) := by
    simp only [Nat.sInf_def (hn _)]
    exact measurable_find (p := fun z k => k ∈ optimalCounts S (F z) l r) hn he
  exact (measurable_of_countable (fun n : ℕ => n-1)).comp h

end OracleCount.GridCone
