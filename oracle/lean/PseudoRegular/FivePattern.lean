module

public import PseudoRegular.BrownianWindow
import Mathlib.Tactic

/-! # Two tests for strictness of the run discount

Both tests use a block of length 28. The saving test (true) has an equally
spaced triple at the three middle windows. The singleton test (false) has a
long crossing between windows 1 and 2 and shorter adjacent crossings. -/

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)

def fiveCenter (s : Bool) : Fin 5 → ℝ :=
  if s then ![4,8,12,16,20] else ![4,8,14,18,24]

/-- The deterministic pattern on a block starting at a. -/
def FivePattern (s : Bool) (a : ℝ) (Z : Set ℝ) : Prop :=
  (∃ x : Fin 5 → ℝ, (∀ i, x i ∈ Z ∧ |x i - (a + fiveCenter s i)| ≤ 0.001) ∧
    (s = true → 2*x 2 = x 1+x 3)) ∧
  ∀ t ∈ Z, t ∈ Icc a (a+28) → ∃ i, |t - (a + fiveCenter s i)| ≤ 0.001

/-- A measurable sufficient test on the starting height and the increment
path, with the time parameter rescaled from [0,28] to the unit interval. -/
def fiveEvent (s : Bool) : Set (ℝ × Path) :=
  {p | ∃ u : Fin 5 → I, (∀ i, p.1 + p.2 (u i) = 0 ∧
    |28*(u i).val - fiveCenter s i| ≤ 0.001) ∧
    (s = true → 2*(u 2).val = (u 1).val + (u 3).val)} ∩
  {p | ∃ u : I, p.1 + p.2 u = 0 ∧ ∀ i, 0.001 ≤ |28*u.val - fiveCenter s i|}ᶜ

theorem fiveEvent_meas (s : Bool) : MeasurableSet (fiveEvent s) := by
  apply MeasurableSet.inter
  · let A := {p : (ℝ × Path) × (Fin 5 → I) | (∀ i, p.1.1 + p.1.2 (p.2 i) = 0 ∧
        |28*(p.2 i).val - fiveCenter s i| ≤ 0.001) ∧
        (s = true → 2*(p.2 2).val = (p.2 1).val + (p.2 3).val)}
    have ha : IsClosed A := by
      simp only [A,ofPred_and,ofPred_forall]
      refine IsClosed.inter (isClosed_iInter fun i =>
        (isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const)) ?_
      exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    convert (isClosedMap_fst_of_compactSpace A ha).measurableSet using 1
    ext p
    simp [A,mem_image]
  · apply MeasurableSet.compl
    let A := {p : (ℝ × Path) × I | p.1.1 + p.1.2 p.2 = 0 ∧
      ∀ i, 0.001 ≤ |28*p.2.val - fiveCenter s i|}
    have ha : IsClosed A := by
      simp only [A,ofPred_and,ofPred_forall]
      exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))
    convert (isClosedMap_fst_of_compactSpace A ha).measurableSet using 1
    ext p
    simp [A,mem_image]

theorem fiveEvent_pattern {s : Bool} {a c : ℝ} {X : Path} {Z : Set ℝ}
    (he : (c,X) ∈ fiveEvent s)
    (hz : ∀ u : I, a + 28*u.val ∈ Z ↔ c + X u = 0) : FivePattern s a Z := by
  obtain ⟨⟨u,hu,hm⟩,hn⟩ := he
  constructor
  · refine ⟨fun i => a + 28*(u i).val, fun i => ⟨(hz _).mpr (hu i).1, ?_⟩, fun hs => ?_⟩
    · rw [add_sub_add_left_eq_sub]
      exact (hu i).2
    · linarith [hm hs]
  · intro t ht hta
    obtain ⟨hl,hr⟩ := hta
    let v : I := ⟨(t-a)/28, by linarith, by linarith⟩
    have hv : a + 28*v.val = t := by dsimp [v]; ring
    by_contra! h
    apply hn
    refine ⟨v, (hz v).mp (hv.symm ▸ ht), fun i => ?_⟩
    have he : 28*v.val - fiveCenter s i = t - (a + fiveCenter s i) := by linarith
    rw [he]
    exact (h i).le

end OracleCount.PseudoRegular
