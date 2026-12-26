module
public import Penalised.FastModulus
import Mathlib.Tactic

/-! Split a fixed-size iid sample according to the *labels* that fall inside a
measurable window. The exterior law carries the entire mass of this slice, so
the new interior time coordinates have an unweighted iid uniform law. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSlice

variable {n : ℕ} {μ : Measure ℝ} {S : Set ℝ} {Q : ℝ → ℝ} {p : ℝ≥0∞}

def slice (S : Set ℝ) (A : Finset (Fin n)) : Set (Fin n → ℝ) :=
  univ.pi fun i => if i ∈ A then S else Sᶜ

theorem slice_meas (hS : MeasurableSet S) (A : Finset (Fin n)) :
    MeasurableSet (slice S A) := by
  apply MeasurableSet.univ_pi
  intro i
  split
  exacts [hS, hS.compl]

theorem mem_slice {A : Finset (Fin n)} {x : Fin n → ℝ} :
    x ∈ slice S A ↔ ∀ i, x i ∈ S ↔ i ∈ A := by
  simp only [slice, mem_pi, mem_univ, forall_true_left]
  exact forall_congr' fun i => by by_cases hi : i ∈ A <;> simp [hi]

abbrev Outside (A : Finset (Fin n)) := {i : Fin n // i ∉ A} → ℝ

/-- Unnormalized law of the variables outside the window. No nonzero
probability assumption is needed, including for empty or full slices. -/
def exterior (μ : Measure ℝ) (S : Set ℝ) (A : Finset (Fin n)) : Measure (Outside A) :=
  (μ S)^A.card • Measure.pi fun _ : {i : Fin n // i ∉ A} => μ.restrict Sᶜ

instance [IsFiniteMeasure μ] (A : Finset (Fin n)) : IsFiniteMeasure (exterior μ S A) where
  measure_univ_lt_top := by
    rw [exterior, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.pow_ne_top (measure_ne_top μ S)).lt_top
      (measure_lt_top _ _)

theorem outside_ae [IsFiniteMeasure μ] (hS : MeasurableSet S) (A : Finset (Fin n)) :
    ∀ᵐ X ∂exterior μ S A, ∀ i, X i ∉ S := by
  have h : ∀ᵐ X ∂(Measure.pi fun _ : {i : Fin n // i ∉ A} => μ.restrict Sᶜ), ∀ i, X i ∉ S :=
    ae_all_iff.mpr fun i =>
      Measure.tendsto_eval_ae_ae (i := i) (μ := fun _ => μ.restrict Sᶜ)
        |>.eventually (ae_restrict_mem hS.compl)
  rw [ae_iff, exterior, smul_apply, smul_eq_mul, ae_iff.mp h, mul_zero]

def index (A : Finset (Fin n)) : A ≃ Fin A.card := A.equivFin

def join (A : Finset (Fin n)) (Q : ℝ → ℝ) (X : Outside A) (U : Fin A.card → ℝ) :
    Fin n → ℝ := fun i =>
  if hi : i ∈ A then Q (U (index A ⟨i,hi⟩)) else X ⟨i,hi⟩

@[simp] theorem join_inside (A : Finset (Fin n)) (Q : ℝ → ℝ) (X : Outside A)
    (U : Fin A.card → ℝ) (i : A) :
    join A Q X U i = Q (U (index A i)) := dite_eq_left i.property

@[simp] theorem join_at (A : Finset (Fin n)) (Q : ℝ → ℝ) (X : Outside A)
    (U : Fin A.card → ℝ) (j : Fin A.card) :
    join A Q X U ((index A).symm j) = Q (U j) := by
  rw [join_inside, Equiv.apply_symm_apply]

@[simp] theorem join_outside (A : Finset (Fin n)) (Q : ℝ → ℝ) (X : Outside A)
    (U : Fin A.card → ℝ) (i : {i : Fin n // i ∉ A}) :
    join A Q X U i = X i := dite_eq_right i.property

theorem join_meas (A : Finset (Fin n)) (hQ : Measurable Q) :
    Measurable (Function.uncurry (join A Q)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ A
  · simp only [Function.uncurry, join, dite_eq_left hi]
    exact hQ.comp ((measurable_pi_apply _).comp measurable_snd)
  · simp only [Function.uncurry, join, dite_eq_right hi]
    exact (measurable_pi_apply _).comp measurable_fst

private theorem join_preimage (A : Finset (Fin n)) (Q : ℝ → ℝ)
    (D : Fin n → Set ℝ) :
    Function.uncurry (join A Q) ⁻¹' univ.pi D =
      (univ.pi fun i : {i : Fin n // i ∉ A} => D i) ×ˢ
        (univ.pi fun j => Q ⁻¹' D ((index A).symm j)) := by
  ext ⟨X,U⟩
  simp only [mem_preimage, mem_prod, mem_pi, mem_univ, forall_true_left,
    Function.uncurry_apply_pair]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [join_outside] using h i,
      fun j => by simpa only [join_at] using h ((index A).symm j)⟩
  · rintro ⟨ho,hi⟩ i
    by_cases h : i ∈ A
    · simpa only [join, dite_eq_left h, Equiv.symm_apply_apply] using hi (index A ⟨i,h⟩)
    · simpa only [join, dite_eq_right h] using ho ⟨i,h⟩


/-- The product of the exterior law with independent uniform coordinates
gives the original iid sample restricted to the specified label slice. -/
theorem join_law [IsFiniteMeasure μ] (A : Finset (Fin n)) (hQ : Measurable Q)
    (hl : p • uniformTime.map Q = μ.restrict S) :
    MeasurePreserving (Function.uncurry (join A Q))
      ((exterior μ S A).prod (iidLaw uniformTime A.card))
      ((iidLaw μ n).restrict (slice S A)) := by
  have hp : p = μ S := by
    have he := congrArg (fun ν : Measure ℝ => ν univ) hl
    simpa [Measure.map_apply hQ] using he
  refine ⟨join_meas A hQ, ?_⟩
  rw [slice, iidLaw, iidLaw, Measure.restrict_pi_pi]
  symm
  refine Measure.pi_eq fun D hD => ?_
  rw [Measure.map_apply (join_meas A hQ) (.univ_pi hD), join_preimage,
    Measure.prod_prod, exterior, smul_apply, smul_eq_mul, Measure.pi_pi,
    Measure.pi_pi, ← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ A)]
  have hin :
      (∏ i : A, μ.restrict (if (i : Fin n) ∈ A then S else Sᶜ) (D i)) =
        (μ S)^A.card * ∏ j, uniformTime (Q ⁻¹' D ((index A).symm j)) := by
    rw [← (index A).prod_comp (fun j => uniformTime (Q ⁻¹' D ((index A).symm j)))]
    simp only [Equiv.symm_apply_apply]
    rw [← Fintype.card_coe A, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ite_eq_left i.property, ← hl, smul_apply, smul_eq_mul, hp, Measure.map_apply hQ (hD i)]
  rw [mul_right_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · convert hin.symm using 1
    congr 2
    exact Subsingleton.elim _ _
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ite_eq_right i.property]

end OracleCount.Penalised.Extreme.Fast.ScanSlice
