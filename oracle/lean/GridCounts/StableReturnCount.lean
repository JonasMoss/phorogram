module
public import GridCounts.StableReturnLimit
public import GridCounts.StableLocal
import Mathlib.Tactic

/-! # Charging missed turns to exceptional sites and local excess

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Bound the span only in the path where the turn is counted. The
other path may make arbitrarily many steps between the returns.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def returnPair (W : ℝ → ℝ) (H s : ℝ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m a f c d : ℕ) : Prop :=
  a ≤ f ∧ f < j ∧ c ≤ d ∧ d ≤ m ∧
    closeReturn W H s (x a) (y c) (x (a+1)) ∧ closeReturn W H s (x f) (y d) (x (f+1))

def returnOpt (W : ℝ → ℝ) (T b H s : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m : ℕ) :=
  (missedKnots x j y m).filter fun i => wideAt W T b x i ∧
    ∃ a f c d, returnPair W H s x j y m a f c d ∧ a ≤ i ∧ i < f ∧ f+1-a ≤ M

def returnAlt (W : ℝ → ℝ) (T b H s : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m : ℕ) :=
  (missedKnots y m x j).filter fun i => wideAt W T b y i ∧
    ∃ a f c d, returnPair W H s x j y m a f c d ∧ c ≤ i ∧ i+2 ≤ d ∧ d-c ≤ M

variable {S : Set ℝ} {l r T b H s γ : ℝ} {W : ℝ → ℝ} {U : Finset ℝ}
  {x y : ℕ → ℝ} {j m M : ℕ}

private theorem return_charge (hf : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hy : Route S l r y m) (hγ : 0 < γ) {I : Finset ℕ}
    (hi : ∀ i ∈ I, i+2 ≤ j)
    (h : ∀ i ∈ I, x (i+1) ∉ U →
      ∃ c d : ℕ, d ≤ m ∧ (∀ t ∈ Finset.Ico c d, localSpan x j M i (y t)) ∧
        γ ≤ ∑ t ∈ Finset.Ico c d, edgeExcess S l (fee W id 0) (y t) (y (t+1))) :
    (I.card:ℝ) ≤ U.card +
      2*(M:ℝ)*(pathCost (fee W id 0) y 0 m - segmentValue S l r (fee W id 0))/γ := by
  let P := fun i => x (i+1) ∈ U
  have hc : (I.filter P).card ≤ U.card := by
    refine Finset.card_le_card_of_injOn (fun i => x (i+1)) (fun _ h => (Finset.mem_filter.mp h).2)
      ?_
    intro i hi' k hk he
    have h₁ := hi i (Finset.mem_filter.mp hi').1
    have h₂ := hi k (Finset.mem_filter.mp hk).1
    exact Nat.succ.inj (hx.mono.injOn (show i+1 ≤ j by omega) (show k+1 ≤ j by omega) he)
  rw [← Finset.card_filter_add_card_filter_not (s := I) P,Nat.cast_add,← hy.edgeExcess_sum]
  refine add_le_add (Nat.cast_le.mpr hc) (localSpan_bound (y := y) hx hγ ?_ ?_)
  · intro t ht
    exact edgeExcess_nonneg hf (hy.left ▸ hy.mem 0 (Nat.zero_le _)) (hy.site ht.le)
      (hy.site ht) (hy.inc t ht) _
  · intro i hi'
    exact h i (Finset.mem_filter.mp hi').1 (Finset.mem_filter.mp hi').2

theorem returnControl.count (h : returnControl S l r T b H s γ W U)
    (hf : (S ∩ Icc l r).Finite) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hy : Route S l r y m) (hγ : 0 < γ) (hs : 0 < s)
    (M : ℕ) :
    let budget := (U.card:ℝ) +
      2*(M:ℝ)*(pathCost (fee W id 0) y 0 m - segmentValue S l r (fee W id 0))/γ
    ((returnOpt W T b H s M x j y m).card:ℝ) ≤ budget ∧
      ((returnAlt W T b H s M x j y m).card:ℝ) ≤ budget := by
  constructor
  · refine return_charge hf hx hy hγ (fun _ hi =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1) ?_
    intro i hi hu
    obtain ⟨hi,hw,a,f,c,d,⟨ha,hf',hc,hd,hl,hr⟩,hai,hif,hM⟩ := Finset.mem_filter.mp hi
    refine ⟨c,d,hd,?_,?_⟩
    · intro t ht
      obtain ⟨ht₁,ht₂⟩ := Finset.mem_Ico.mp ht
      have ht' := (ht₂.trans_le hd).le
      exact ⟨a,f+1,hai,by omega,hf',hM,
        (sub_pos.mp (hs.trans_le hl.1)).le.trans (hy.mono.monotoneOn (hc.trans hd) ht' ht₁),
        (hy.mono ht' hd ht₂).trans (sub_pos.mp (hs.trans_le hr.2.1))⟩
    by_contra! he
    exact (Finset.mem_filter.mp hi).2.2 ((h hx hb hy ha hf' hc hd hl hr he.le).1 i hai hif hw hu)
  · refine return_charge hf hy hy hγ (fun _ hi =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1) ?_
    intro i hi hu
    obtain ⟨hi,hw,a,f,c,d,⟨ha,hf',hc,hd,hl,hr⟩,hci,hid,hM⟩ := Finset.mem_filter.mp hi
    refine ⟨c,d,hd,?_,?_⟩
    · intro t ht
      obtain ⟨ht₁,ht₂⟩ := Finset.mem_Ico.mp ht
      have ht' := (ht₂.trans_le hd).le
      exact ⟨c,d,hci,hid,hd,hM,hy.mono.monotoneOn (hc.trans hd) ht' ht₁,hy.mono ht' hd ht₂⟩
    by_contra! he
    exact (Finset.mem_filter.mp hi).2.2 ((h hx hb hy ha hf' hc hd hl hr he.le).2 i hci hid hw hu)

end OracleCount.GridCone
