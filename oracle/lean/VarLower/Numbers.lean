module

public import VarLower.Resample
public import CountClt.Unordered
import Mathlib.Tactic

/-!
# The mean over the new data depends on the numbers only

Resample all windows. The mean of a statistic of the data in the windows, given the old sample, is a
function of the numbers of old observations in the windows (`numbers`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace VarLower
open OracleCount (Batch draw countIn)

variable {M n : ℕ} {W : Fin M → Set ℝ} {s : Finset (Fin M)} {P : Measure ℝ}

/-- The sample with new data in the windows `W j`, `j ∈ s`. -/
def renew (W : Fin M → Set ℝ) (s : Finset (Fin M)) (p : (Fin n → ℝ) × (Fin n → Fin M → ℝ)) :
    Fin n → ℝ := fun i => refill W s (p.1 i, p.2 i)

open Classical in
/-- The window of a point. -/
def label (W : Fin M → Set ℝ) (x : ℝ) : Option (Fin M) :=
  if h : ∃ j, x ∈ W j then some h.choose else none

theorem label_eq (hW : Pairwise fun i j => Disjoint (W i) (W j)) {x : ℝ} {j : Fin M} :
    label W x = some j ↔ x ∈ W j := by
  classical
  unfold label
  constructor
  · intro h
    split_ifs at h with h1
    have := h1.choose_spec
    rwa [Option.some_inj.1 h] at this
  · intro h
    have h1 : ∃ j, x ∈ W j := ⟨j, h⟩
    rw [dite_eq_left h1, Option.some_inj]
    by_contra h2
    exact disjoint_left.1 (hW h2) h1.choose_spec h

theorem label_none (hW : Pairwise fun i j => Disjoint (W i) (W j)) {x : ℝ} :
    label W x = none ↔ ∀ j, x ∉ W j := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' fun j => (label_eq hW).not

open Classical in
theorem countIn_eq (S : Set ℝ) (X : Fin n → ℝ) :
    countIn S (draw n X) = (Finset.univ.filter fun i => X i ∈ S).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if X i ∈ S then 1 else 0) = _
  congr

/-- Two samples with the same numbers in the windows can be matched. -/
theorem exists_match (hW : Pairwise fun i j => Disjoint (W i) (W j)) {X X' : Fin n → ℝ}
    (h : ∀ j, countIn (W j) (draw n X) = countIn (W j) (draw n X')) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, label W (X' (σ i)) = label W (X i) := by
  classical
  have h1 (Y : Fin n → ℝ) (j : Fin M) :
      Fintype.card {i // label W (Y i) = some j} = countIn (W j) (draw n Y) := by
    rw [countIn_eq, Fintype.card_subtype]
    congr 1; ext i; simp [label_eq hW]
  have h2 (Y : Fin n → ℝ) : Fintype.card {i // label W (Y i) = none} +
      ∑ j, Fintype.card {i // label W (Y i) = some j} = n := by
    have := Fintype.card_congr (Equiv.sigmaFiberEquiv fun i => label W (Y i))
    rw [Fintype.card_sigma, Fintype.sum_option, Fintype.card_fin] at this
    exact this
  have h3 (c : Option (Fin M)) : Fintype.card {i // label W (X i) = c} =
      Fintype.card {i // label W (X' i) = c} := by
    cases c with
    | some j => rw [h1, h1, h j]
    | none =>
      have a := h2 X
      have b := h2 X'
      simp only [h1, h] at a b
      omega
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (h3 c),
    fun i => Equiv.ofFiberEquiv_map (g := fun i => label W (X' i)) _ i⟩

/-- A statistic that is a function of the numbers of observations in the subsets of the windows. -/
def Inside (W : Fin M → Set ℝ) (T : Batch → ℂ) : Prop := ∀ w w' : Batch,
  (∀ j S, MeasurableSet S → S ⊆ W j → countIn S w = countIn S w') → T w = T w'

/-- New data depend on the window of the old point only. -/
theorem refill_label (hW : Pairwise fun i j => Disjoint (W i) (W j)) {x x' : ℝ} {y : Fin M → ℝ}
    (h : label W x' = label W x) {j : Fin M} {S : Set ℝ} (hS : S ⊆ W j) :
    refill W Finset.univ (x, y) ∈ S ↔ refill W Finset.univ (x', y) ∈ S := by
  cases hl : label W x with
  | none =>
    rw [hl] at h
    rw [label_none hW] at h hl
    rw [refill_out fun j _ => hl j, refill_out fun j _ => h j]
    exact ⟨fun k => absurd (hS k) (hl j), fun k => absurd (hS k) (h j)⟩
  | some i =>
    rw [hl] at h
    rw [label_eq hW] at h hl
    rw [refill_in hW (Finset.mem_univ i) hl, refill_in hW (Finset.mem_univ i) h]

/-- **The mean over the new data** depends on the numbers of old observations only. -/
theorem numbers {Q : Measure (Fin M → ℝ)} [IsProbabilityMeasure Q]
    (hW : Pairwise fun i j => Disjoint (W i) (W j)) {T : Batch → ℂ} (hT : Inside W T)
    {X X' : Fin n → ℝ} (h : ∀ j, countIn (W j) (draw n X) = countIn (W j) (draw n X')) :
    ∫ z, T (draw n (renew W Finset.univ (X, z))) ∂(Measure.pi fun _ : Fin n => Q) =
      ∫ z, T (draw n (renew W Finset.univ (X', z))) ∂(Measure.pi fun _ : Fin n => Q) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_match hW h
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin n => Q) σ).integral_comp
    (MeasurableEquiv.measurableEmbedding _)
    fun z => T (draw n (renew W Finset.univ (X', z)))
  rw [← h1]
  refine integral_congr_ae (.of_forall fun z => hT _ _ fun j S _ hS => ?_)
  have e (i : Fin n) : renew W Finset.univ (X', MeasurableEquiv.piCongrLeft (fun _ => Fin M → ℝ) σ z)
      (σ i) = refill W Finset.univ (X' (σ i), z i) := by
    unfold renew
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have k (i : Fin n) : renew W Finset.univ (X, z) i ∈ S ↔ renew W Finset.univ
      (X', MeasurableEquiv.piCongrLeft (fun _ => Fin M → ℝ) σ z) (σ i) ∈ S := by
    rw [e]; exact refill_label hW (hσ i) hS
  rw [countIn_eq, countIn_eq]
  refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ i' _ e => σ.injective e)
    fun i hi => ⟨σ.symm i, ?_, by simp⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (k i).1 hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [k, Equiv.apply_symm_apply]; exact hi

end VarLower
