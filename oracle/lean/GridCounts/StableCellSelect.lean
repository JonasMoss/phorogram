module
public import GridCounts.StableCellTree
public import GridCounts.StableCellTrace
import Mathlib.Tactic

/-! # Excluding large families of exceptional time cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The cell set can depend on the entire sample. Sum over every
possible subset, with a weight determined by the dyadic ancestors
of its members. Independence is needed only within each fixed set.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def cellEvent (a D : ℝ) (Q : ℕ → Set (ℝ → ℝ)) (i : ℕ) :=
  (slopeTrace (a+i*D) (a+((i:ℝ)+1)*D)) ⁻¹' Q i

def cellSmall (a D : ℝ) (J : ℕ) (Q : ℕ → Set (ℝ → ℝ)) : Prop :=
  (∀ i, MeasurableSet (Q i)) ∧
    ∀ i, lineLaw.real (cellEvent a D Q i) ≤ (1/8:ℝ)^(2*J+2)

variable {D a q : ℝ} {J : ℕ} {Q : ℕ → Set (ℝ → ℝ)}

theorem cellSmall.joint (hq : cellSmall a D J Q) (hD : 0 < D) (I : Finset ℕ) :
    lineLaw.real (⋂ i ∈ I, cellEvent a D Q i) ≤ (1/8:ℝ)^((2*J+2)*I.card) := by
  have hi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (cell_trace_indep (a := a) hD)
    I (fun i _ => hq.1 i)
  unfold cellEvent
  rw [measureReal_def,hi,ENNReal.toReal_prod,pow_mul,← prod_const (s := I)]
  exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => hq.2 i)

theorem cellSmall.select (hq : cellSmall a D J Q) (hD : 0 < D) (h m : ℕ) :
    ∃ E : Set (Path × Path), lineLaw.real E ≤ 2*(1/8:ℝ)^m ∧
      ∀ p ∉ E, ∀ I ⊆ range (2^h), (∀ i ∈ I, p ∈ cellEvent a D Q i) →
        (2*J+2)*I.card ≤ nodes h I + m := by
  let F (I : Finset ℕ) := {p | nodes h I + m < (2*J+2)*I.card ∧
    p ∈ ⋂ i ∈ I, cellEvent a D Q i}
  let V := (range (2^h)).powerset
  refine ⟨⋃ I ∈ V, F I,?_,?_⟩
  · have hf (I) (_ : I ∈ V) : lineLaw.real (F I) ≤ (1/8:ℝ)^nodes h I * (1/8:ℝ)^m := by
      rw [← pow_add]
      by_cases he : nodes h I + m < (2*J+2)*I.card
      · exact (measureReal_mono (μ := lineLaw) (fun _ hp => hp.2 :
          F I ⊆ ⋂ i ∈ I, cellEvent a D Q i)).trans
          ((hq.joint hD I).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) he.le))
      simp [F,he]
    refine (measureReal_biUnion_finset_le V F).trans ((sum_le_sum hf).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (cell_tree_sum h) (by positivity)
  intro p hp I hi h
  exact le_of_not_gt fun he => hp (Set.mem_biUnion (mem_powerset.mpr hi)
    ⟨he, Set.mem_iInter₂.mpr h⟩)

end OracleCount.GridCone
