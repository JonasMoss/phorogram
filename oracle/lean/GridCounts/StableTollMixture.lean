module
public import GridCounts.StableTollPick
import Mathlib.Tactic

/-! # Selecting one price across a mixture of lengths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The bad prices can depend on each length. Average first over prices,
then bound the exceptional mass of lengths at one fixed price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {n : ℕ} {I : Finset ℕ} {g : ℕ → ℝ} {q M ε : ℝ}

theorem tollMany.total {E : ℕ → Set (Path × Path)} (hq : 0 < q)
    (h : tollMany n q (fun f => lineLaw.real (E f) ≤ q)) :
    ∑ f ∈ range n, lineLaw.real (E f) ≤ 2*q*n := by
  obtain ⟨I,hI,hs⟩ := h
  calc
    _ ≤ ∑ f ∈ range n, (q + if f ∈ I then (1:ℝ) else 0) := by
      refine sum_le_sum fun f hf => ?_
      split
      · exact measureReal_le_one.trans (le_add_of_nonneg_left hq.le)
      rename_i hh
      rw [add_zero]
      exact hs f (mem_range.mp hf) hh
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,
        nsmul_eq_mul,mul_one]
      have hh : (((range n).filter fun f => f ∈ I).card:ℝ) ≤ I.card :=
        Nat.cast_le.mpr (card_le_card (fun _ hf => (mem_filter.mp hf).2))
      linarith only [hh,hI]

/-- A price good for a prescribed mixture of lengths in expectation. -/
theorem tollMany.price {E : ℕ → ℕ → Set (Path × Path)} (hn : 0 < n) (hq : 0 < q)
    (hg : ∀ i ∈ I, 0 ≤ g i) (hM : ∑ i ∈ I, g i ≤ M)
    (h : ∀ i ∈ I, tollMany n q (fun f => lineLaw.real (E i f) ≤ q)) :
    ∃ f < n, ∑ i ∈ I, g i * lineLaw.real (E i f) ≤ 2*q*M := by
  by_contra! hh
  have h₁ : (∑ _f ∈ range n, 2*q*M) <
      ∑ f ∈ range n, ∑ i ∈ I, g i * lineLaw.real (E i f) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') fun f hf => hh f (mem_range.mp hf)
  rw [sum_const,card_range,nsmul_eq_mul,sum_comm] at h₁
  refine h₁.not_ge ?_
  calc
    _ ≤ ∑ i ∈ I, g i * (2*q*n) := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tollMany.total hq (h i hi)) (hg i hi)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 2*q*n)).trans_eq (by ring)
/-- A single price leaves at most ε times the prescribed total mass
on failed tests, apart from a set of samples of probability at most q. -/
theorem tollMany.mixture (hn : 0 < n) (hε : 0 < ε) (hq : 0 < q)
    (hg : ∀ i ∈ I, 0 ≤ g i) (hM : 0 < M) (h : ∑ i ∈ I, g i ≤ M)
    (P : ℕ → ℕ → Path × Path → Prop)
    (hp : ∀ i ∈ I, tollMany n (ε*q/2) fun f =>
      ∃ E : Set (Path × Path), lineLaw.real E ≤ ε*q/2 ∧ ∀ p ∉ E, P i f p) :
    ∃ f < n, ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
      ∑ i ∈ I, (if P i f p then 0 else g i) ≤ ε*M := by
  let F i f := {p | ¬ P i f p}
  have hf (i) (hi : i ∈ I) : tollMany n (ε*q/2) (fun f => lineLaw.real (F i f) ≤ ε*q/2) := by
    apply (hp i hi).mono
    rintro f ⟨E,hE,he⟩
    exact (measureReal_mono (show F i f ⊆ E from fun p hp =>
      by_contra fun hh => hp (he p hh))).trans hE
  obtain ⟨f,hf',he⟩ := tollMany.price hn (by positivity : 0 < ε*q/2) hg h hf
  let A (i : ℕ) := toMeasurable lineLaw (F i f)
  let V (i : ℕ) := (A i).indicator (fun _ => g i)
  let X (p : Path × Path) := ∑ i ∈ I, V i p
  have hi (i : ℕ) (_ : i ∈ I) : Integrable (V i) lineLaw :=
    (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  have hx : Integrable X lineLaw := integrable_finsetSum _ hi
  have hv (i) (h : i ∈ I) (p) : 0 ≤ V i p := Set.indicator_nonneg (fun _ _ => hg i h) _
  have hn' : 0 ≤ᵐ[lineLaw] X := Eventually.of_forall fun p => sum_nonneg fun i hi => hv i hi p
  have hm : ∫ p, X p ∂lineLaw ≤ ε*M*q := by
    unfold X
    rw [integral_finsetSum _ hi]
    refine le_trans ?_ (he.trans_eq (by ring))
    refine (sum_congr rfl fun i _ => ?_).le
    unfold V A
    rw [integral_indicator_const _ (measurableSet_toMeasurable _ _),
      smul_eq_mul,measureReal_def,measure_toMeasurable,← measureReal_def,mul_comm]
  refine ⟨f,hf',{p | ε*M ≤ X p},le_of_mul_le_mul_left
    ((mul_meas_ge_le_integral_of_nonneg hn' hx _).trans hm) (by positivity),?_⟩
  intro p hp
  refine le_trans ?_ (not_le.mp (show ¬ ε*M ≤ X p from hp)).le
  refine sum_le_sum fun i hi => ?_
  split
  · exact hv i hi p
  rename_i hh
  exact (Set.indicator_of_mem (show p ∈ A i from subset_toMeasurable lineLaw (F i f) hh)
    (fun _ => g i)).symm.le

end OracleCount.GridCone
