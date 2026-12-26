module

public import JumpRisk.LineTree.Height
public import JumpRisk.LineTree.Density
public import Mathlib.Probability.Independence.Basic

/-! # Three parts of one sample, seen from a unit interval

The sample is shifted by k, so that the interval (k,k+1] becomes (0,1], and cut into three parts
of n/3 observations. The parts are independent samples from the shifted law. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
variable {n : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- The places of the three parts. -/
def place (n : ℕ) : (Fin (n/3) ⊕ Fin (n/3)) ⊕ Fin (n/3) → Fin n
  | .inl (.inl i) => ⟨i, by omega⟩
  | .inl (.inr i) => ⟨n/3 + i, by omega⟩
  | .inr i => ⟨n/3 + n/3 + i, by omega⟩

theorem place_injective (n : ℕ) : Function.Injective (place n) := by
  rintro ((i | i) | i) ((j | j) | j) h <;> simp only [place, Fin.mk.injEq] at h <;>
    first | omega | (congr; omega)

/-- The three parts of the shifted sample. -/
def parts (k : ℤ) (X : Fin n → ℝ) : Three (n/3) :=
  ((fun i => X (place n (.inl (.inl i))) - k, fun i => X (place n (.inl (.inr i))) - k),
    fun i => X (place n (.inr i)) - k)

/-- Observations at different places are a sample. -/
theorem reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] {φ : ι' → ι} (hφ : φ.Injective) :
    MeasurePreserving (fun (X : ι → ℝ) i => X (φ i)) (Measure.pi fun _ => P)
      (Measure.pi fun _ => P) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 : iIndepFun (fun i (X : ι → ℝ) => X i) (Measure.pi fun _ => P) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map fun i =>
    (measurable_pi_apply (φ i)).aemeasurable).mp (h1.precomp hφ)
  simp only [(measurePreserving_eval (fun _ : ι => P) _).map_eq] at h2
  exact h2

/-- **The law of the parts.** -/
theorem parts_law (n : ℕ) (k : ℤ) : MeasurePreserving (parts (n := n) k) (Measure.pi fun _ => P)
    (threeLaw (moved P k) (n/3)) := by
  have hk : Measurable fun x : ℝ => x - k := by fun_prop
  have := moved_prob P k
  have h1 := measurePreserving_pi (fun _ : Fin n => P) (fun _ => moved P k)
    fun _ => hk.measurePreserving P
  have h2 := (reindex (P := moved P k) (place_injective n)).comp h1
  have h3 := (measurePreserving_sumPiEquivProdPi_symm
    fun _ : (Fin (n/3) ⊕ Fin (n/3)) ⊕ Fin (n/3) => moved P k).symm
  have h4 := (measurePreserving_sumPiEquivProdPi_symm
    fun _ : Fin (n/3) ⊕ Fin (n/3) => moved P k).symm
  exact (h4.prod (MeasurePreserving.id _)).comp (h3.comp h2)

end OracleCount.JumpRisk
