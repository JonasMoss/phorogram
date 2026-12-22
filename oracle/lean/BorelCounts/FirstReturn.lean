module

public import BorelCounts.Renewal
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw
import Mathlib.Tactic

/-! First return times of the centred Poisson(1) walk. The probability of a first
return at time `k` is the Borel weight `p_k`, and successive return lengths are
independent with this law. -/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount

/-- Sum of the `j` increments starting at index `a`. -/
def count (x : ℕ → ℕ) (a j : ℕ) : ℕ := ∑ i ∈ range j, x (a + i)

/-- The walk `∑ (x_i - 1)` started at index `a` first returns to zero after `k` steps. -/
def FirstReturn (x : ℕ → ℕ) (a k : ℕ) : Prop :=
  1 ≤ k ∧ count x a k = k ∧ ∀ j, 1 ≤ j → j < k → count x a j ≠ j

/-- Successive return lengths from index `a` begin with the given list. -/
def ReturnList (x : ℕ → ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | a, k :: ks => FirstReturn x a k ∧ ReturnList x (a + k) ks

theorem count_congr {x y : ℕ → ℕ} {a j : ℕ} (h : ∀ i ∈ Ico a (a + j), x i = y i) :
    count x a j = count y a j :=
  sum_congr rfl fun i hi => h _ (by have := mem_range.mp hi; simp [this])

theorem count_add (x : ℕ → ℕ) (a j m : ℕ) :
    count x a (j + m) = count x a j + count x (a + j) m := by
  unfold count
  rw [sum_range_add]
  simp only [add_assoc]

theorem FirstReturn.congr {x y : ℕ → ℕ} {a k : ℕ} (h : ∀ i ∈ Ico a (a + k), x i = y i) :
    FirstReturn x a k ↔ FirstReturn y a k := by
  have hc (j : ℕ) (hj : j ≤ k) : count x a j = count y a j :=
    count_congr fun i hi => h i (by simp only [mem_Ico] at hi ⊢; omega)
  unfold FirstReturn
  rw [hc k le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => ?_
  exact forall_congr' fun _ => forall_congr' fun hj => by rw [hc j hj.le]

theorem ReturnList.congr {x y : ℕ → ℕ} {ks : List ℕ} {a : ℕ}
    (h : ∀ i ∈ Ico a (a + ks.sum), x i = y i) : ReturnList x a ks ↔ ReturnList y a ks := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih =>
    rw [List.sum_cons] at h
    refine and_congr (FirstReturn.congr fun i hi => h i ?_) (ih fun i hi => h i ?_) <;>
      simp only [mem_Ico] at hi ⊢ <;> omega

theorem FirstReturn.unique {x : ℕ → ℕ} {a j k : ℕ} (hj : FirstReturn x a j)
    (hk : FirstReturn x a k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact (hk.2.2 j hj.1 h hj.2.1).elim
  · exact h
  · exact (hj.2.2 k hk.1 h hk.2.1).elim

/-- Decompose a return at time `n` at the first return. -/
theorem return_iff_first {x : ℕ → ℕ} {a n : ℕ} (hn : 1 ≤ n) :
    count x a n = n ↔ ∃ k ∈ Icc 1 n, FirstReturn x a k ∧ count x (a + k) (n - k) = n - k := by
  classical
  constructor
  · intro h
    have hex : ∃ k, 1 ≤ k ∧ count x a k = k := ⟨n, hn, h⟩
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    have hle : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn, h⟩
    refine ⟨Nat.find hex, mem_Icc.mpr ⟨h1, hle⟩, ⟨h1, h2, fun j hj hlt he =>
      Nat.find_min hex hlt ⟨hj, he⟩⟩, ?_⟩
    have := count_add x a (Nat.find hex) (n - Nat.find hex)
    rw [Nat.add_sub_cancel' hle] at this
    omega
  · rintro ⟨k, hk, hf, hc⟩
    have hle := (mem_Icc.mp hk).2
    have := count_add x a k (n - k)
    rw [Nat.add_sub_cancel' hle, hf.2.1, hc] at this
    omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℕ}

/-- Extend a finite window of integers by zero. -/
def windowExt (S : Finset ℕ) (v : S → ℕ) (i : ℕ) : ℕ := if h : i ∈ S then v ⟨i, h⟩ else 0

omit [MeasurableSpace Ω] in
theorem local_preimage (S : Finset ℕ) {p : (ℕ → ℕ) → Prop}
    (hp : ∀ x y : ℕ → ℕ, (∀ i ∈ S, x i = y i) → (p x ↔ p y)) :
    {ω | p fun i => ξ i ω} = (fun ω (i : S) => ξ i ω) ⁻¹' {v | p (windowExt S v)} := by
  ext ω
  exact hp _ _ fun i hi => by simp [windowExt, hi]

theorem measurable_local (hm : ∀ i, Measurable (ξ i)) (S : Finset ℕ) {p : (ℕ → ℕ) → Prop}
    (hp : ∀ x y : ℕ → ℕ, (∀ i ∈ S, x i = y i) → (p x ↔ p y)) :
    MeasurableSet {ω | p fun i => ξ i ω} := by
  rw [local_preimage S hp]
  exact (Measurable.of_eval fun i : S => hm i) (Set.to_countable {v | p (windowExt S v)}).measurableSet

/-- Events read off disjoint finite windows are independent. -/
theorem local_indep (hi : iIndepFun ξ P) (hm : ∀ i, Measurable (ξ i)) {S T : Finset ℕ}
    (hST : Disjoint S T) {p q : (ℕ → ℕ) → Prop}
    (hp : ∀ x y : ℕ → ℕ, (∀ i ∈ S, x i = y i) → (p x ↔ p y))
    (hq : ∀ x y : ℕ → ℕ, (∀ i ∈ T, x i = y i) → (q x ↔ q y)) :
    P.real {ω | p (fun i => ξ i ω) ∧ q (fun i => ξ i ω)} =
      P.real {ω | p fun i => ξ i ω} * P.real {ω | q fun i => ξ i ω} := by
  have h := (hi.indepFun_finset S T hST hm).measure_inter_preimage_eq_mul
    {v | p (windowExt S v)} {v | q (windowExt T v)}
    (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
  rw [← local_preimage S hp, ← local_preimage T hq] at h
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← h]
  rfl

/-- Sums of independent Poisson(1) increments are Poisson. -/
theorem count_law (hi : iIndepFun ξ P) (hm : ∀ i, Measurable (ξ i))
    (hl : ∀ i, HasLaw (ξ i) (poissonMeasure 1) P) (a : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    HasLaw (fun ω => count (fun i => ξ i ω) a j) (poissonMeasure (j : ℝ≥0)) P := by
  induction j, hj using Nat.le_induction with
  | base => simpa [count] using hl a
  | succ j hj ih =>
    have hd : Disjoint (Ico a (a + j)) {a + j} := by simp
    have h := (hi.indepFun_finset _ _ hd hm).comp
      (φ := fun v => count (windowExt (Ico a (a + j)) v) a j)
      (ψ := fun v : ({a + j} : Finset ℕ) → ℕ => v ⟨a + j, mem_singleton_self _⟩)
      (measurable_of_countable _) (measurable_of_countable _)
    have h' : IndepFun (fun ω => count (fun i => ξ i ω) a j) (ξ (a + j)) P := by
      convert h using 1
      · ext ω
        exact count_congr fun i hi => by simp only [windowExt, hi, dite_true]
      · rfl
    have := h'.hasLaw_add_poissonMeasure ih (hl (a + j))
    push_cast
    convert this using 1
    ext ω
    simp [count, sum_range_succ]

theorem return_prob (hi : iIndepFun ξ P) (hm : ∀ i, Measurable (ξ i))
    (hl : ∀ i, HasLaw (ξ i) (poissonMeasure 1) P) (a j : ℕ) :
    P.real {ω | count (fun i => ξ i ω) a j = j} = returnMass j := by
  have : IsProbabilityMeasure P := hi.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [count]
  · rw [returnMass_eq_poisson]
    exact (count_law hi hm hl a hj).measureReal_eq (p := fun k => k = j) .of_discrete

theorem count_local (a j n : ℕ) (x y : ℕ → ℕ) (h : ∀ i ∈ Ico a (a + j), x i = y i) :
    count x a j = n ↔ count y a j = n := by rw [count_congr h]

/-- **First return law.** For independent Poisson(1) increments the walk
`∑ (ξ_i - 1)` first returns to zero at time `k` with probability `e^{-k} k^{k-1}/k!`. -/
theorem first_return_prob (hi : iIndepFun ξ P) (hm : ∀ i, Measurable (ξ i))
    (hl : ∀ i, HasLaw (ξ i) (poissonMeasure 1) P) (a k : ℕ) :
    P.real {ω | FirstReturn (fun i => ξ i ω) a k} = borelMass k := by
  have : IsProbabilityMeasure P := hi.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [FirstReturn]
  refine renewal_unique (q := fun k => P.real {ω | FirstReturn (fun i => ξ i ω) a k}) ?_ k hk
  intro n hn
  let E : ℕ → Set Ω := fun k => {ω | FirstReturn (fun i => ξ i ω) a k ∧
    count (fun i => ξ i ω) (a + k) (n - k) = n - k}
  have hE : {ω | count (fun i => ξ i ω) a n = n} = ⋃ k ∈ Icc 1 n, E k := by
    ext ω
    simp only [Set.mem_ofPred_eq, return_iff_first hn, Set.mem_iUnion, E, exists_prop]
  rw [← return_prob hi hm hl a n, hE, measureReal_biUnion_finset]
  · refine sum_congr rfl fun k hk => ?_
    have hk' := (mem_Icc.mp hk).2
    rw [← return_prob hi hm hl (a + k) (n - k)]
    refine local_indep hi hm (S := Ico a (a + k)) (T := Ico (a + k) (a + k + (n - k)))
      (Ico_disjoint_Ico_consecutive _ _ _) (p := fun x => FirstReturn x a k)
      (q := fun x => count x (a + k) (n - k) = n - k) (fun _ _ => FirstReturn.congr) ?_
    exact count_local _ _ _
  · intro j _ k _ hjk
    refine Set.disjoint_left.mpr fun ω h₁ h₂ => hjk (h₁.1.unique h₂.1)
  · intro k _
    exact measurable_local hm (Ico a (a + k)) (p := fun x => FirstReturn x a k)
        (fun _ _ => FirstReturn.congr) |>.inter
      (measurable_local hm (Ico (a + k) (a + k + (n - k)))
        (p := fun x => count x (a + k) (n - k) = n - k) (count_local _ _ _))

/-- **Renewal structure.** Successive return lengths are independent Borel(1) variables:
the first lengths are `k_1, ..., k_r` with probability `p_{k_1} ⋯ p_{k_r}`. -/
theorem return_list_prob (hi : iIndepFun ξ P) (hm : ∀ i, Measurable (ξ i))
    (hl : ∀ i, HasLaw (ξ i) (poissonMeasure 1) P) (a : ℕ) (ks : List ℕ) :
    P.real {ω | ReturnList (fun i => ξ i ω) a ks} = (ks.map borelMass).prod := by
  have : IsProbabilityMeasure P := hi.isProbabilityMeasure
  induction ks generalizing a with
  | nil => simp [ReturnList]
  | cons k ks ih =>
    rw [List.map_cons, List.prod_cons, ← ih (a + k), ← first_return_prob hi hm hl a k]
    exact local_indep hi hm (S := Ico a (a + k)) (T := Ico (a + k) (a + k + ks.sum))
      (Ico_disjoint_Ico_consecutive _ _ _) (p := fun x => FirstReturn x a k)
      (q := fun x => ReturnList x (a + k) ks) (fun _ _ => FirstReturn.congr)
      (fun _ _ => ReturnList.congr)

/-- The first return law for a finite vector with the product Poisson(1) law. -/
theorem first_return_pi {k : ℕ} (hk : 1 ≤ k) :
    (Measure.pi fun _ : Fin k => poissonMeasure 1).real
      {x | ∑ i, x i = k ∧ ∀ j : ℕ, 1 ≤ j → j < k → ∑ i : Fin k with i.val < j, x i ≠ j} =
        Real.exp (-k) * (k : ℝ) ^ (k - 1) / k.factorial := by
  let μ := Measure.infinitePi fun _ : ℕ => poissonMeasure 1
  let ξ : ℕ → (ℕ → ℕ) → ℕ := fun i x => x i
  have hi : iIndepFun ξ μ := iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id
  have hm (i : ℕ) : Measurable (ξ i) := measurable_pi_apply i
  have hl (i : ℕ) : HasLaw (ξ i) (poissonMeasure 1) μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => poissonMeasure 1) i).hasLaw
  have hp : HasLaw (fun ω (i : Fin k) => ξ i ω) (Measure.pi fun _ : Fin k => poissonMeasure 1) μ :=
    (hi.precomp Fin.val_injective).hasLaw_pi fun i => hl i
  rw [← borelMass_eq (by omega : k ≠ 0), ← first_return_prob hi hm hl 0 k]
  rw [← hp.measureReal_eq (Set.to_countable _).measurableSet]
  congr 1
  ext ω
  have hc (j : ℕ) (hj : j ≤ k) : count (fun i => ξ i ω) 0 j = ∑ i : Fin k with i.val < j, ω i := by
    unfold count
    simp only [zero_add, ξ]
    symm
    refine sum_nbij (fun i => i.val) ?_ ?_ ?_ ?_
    · intro i hi; simpa using hi
    · exact fun _ _ _ _ h => Fin.ext h
    · intro i hi
      have := mem_range.mp hi
      exact ⟨⟨i, by omega⟩, by simpa using this, rfl⟩
    · intros; rfl
  have hk' : ∑ i : Fin k, ω i = count (fun i => ξ i ω) 0 k := by
    rw [hc k le_rfl, filter_true_of_mem fun i _ => i.isLt]
  simp only [Set.mem_ofPred_eq, FirstReturn, hk, true_and, ← hk', ξ]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ =>
    forall_congr' fun hj => ?_
  rw [← hc j hj.le]

end OracleCount
