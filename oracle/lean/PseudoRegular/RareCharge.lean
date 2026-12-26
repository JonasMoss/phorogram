module

public import PseudoRegular.SixMerge
import Mathlib.Tactic

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

/-- A prefix count with a budget for its expected terminal value. -/
structure Charge (m : ℕ) (c : ℝ) where
  val : (ℕ → ℝ) → ℕ → ℝ
  mono : ∀ g, Monotone (val g)
  nonneg : ∀ g i, 0 ≤ val g i
  int : Integrable (fun g => val g m) gaussLaw
  bound : (∫ g, val g m ∂gaussLaw) ≤ c

namespace Charge
variable {m : ℕ} {c : ℝ} {ι : Type} {s : Finset ι} {f : ι → ℝ}

def sum (m : ℕ) (s : Finset ι) {f : ι → ℝ} (F : ∀ a, Charge m (f a)) :
    Charge m (∑ a ∈ s, f a) where
  val g i := ∑ a ∈ s, (F a).val g i
  mono g _ _ h := Finset.sum_le_sum fun a _ => (F a).mono g h
  nonneg g i := Finset.sum_nonneg fun a _ => (F a).nonneg g i
  int := integrable_finsetSum _ fun a _ => (F a).int
  bound := by
    rw [integral_finsetSum _ fun a _ => (F a).int]
    exact Finset.sum_le_sum fun a _ => (F a).bound

theorem step (F : ∀ a, Charge m (f a)) {a : ι} (ha : a ∈ s)
    {i j : ℕ} (hij : i ≤ j) {g : ℕ → ℝ}
    (h : (F a).val g i + 1 ≤ (F a).val g j) :
    (sum m s F).val g i + 1 ≤ (sum m s F).val g j := by
  rw [add_comm,← le_sub_iff_add_le]
  change 1 ≤ (∑ b ∈ s, (F b).val g j) - ∑ b ∈ s, (F b).val g i
  rw [← Finset.sum_sub_distrib]
  exact (le_sub_iff_add_le.mpr ((add_comm _ _).trans_le h)).trans
    (Finset.single_le_sum (f := fun b => (F b).val g j - (F b).val g i)
      (fun b _ => sub_nonneg.mpr ((F b).mono g hij)) ha)

def atPoint (m p : ℕ) (E : Set (ℕ → ℝ)) (he : MeasurableSet E) (hb : gaussLaw.real E ≤ c) :
    Charge m c where
  val g j := if p ≤ j then E.indicator (fun _ => (1:ℝ)) g else 0
  mono g i j hij := by
    have h0 : 0 ≤ E.indicator (fun _ => (1:ℝ)) g := indicator_nonneg (fun _ _ => zero_le_one) _
    dsimp only
    split_ifs <;> first | omega | exact le_rfl
  nonneg g j := by
    split
    · exact indicator_nonneg (fun _ _ => zero_le_one) _
    · exact le_rfl
  int := by
    by_cases hp : p ≤ m
    · simp only [ite_eq_left hp]
      exact (integrable_const _).indicator he
    · simp only [ite_eq_right hp]
      exact integrable_const _
  bound := by
    by_cases hp : p ≤ m
    · simp only [ite_eq_left hp,integral_indicator he,setIntegral_const,smul_eq_mul,mul_one]
      exact hb
    · simp only [ite_eq_right hp,integral_zero]
      exact measureReal_nonneg.trans hb

def weaken (F : Charge m c) {d : ℝ} (h : c ≤ d) : Charge m d :=
  ⟨F.val,F.mono,F.nonneg,F.int,F.bound.trans h⟩

end Charge
end OracleCount.PseudoRegular
