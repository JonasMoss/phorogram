module
public import Penalised.FastRefreshNormal
import Mathlib.Tactic

/-! A coordinate absent from a statistic. These are pointwise tests on the selection rule, with no filtration hypotheses. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshBlind
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal
open scoped Classical

variable {ι : Type} {i j : ι} {F G : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}

def Blind (i : ι) (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y, (∀ k, k ≠ i → x k = y k) → F x = F y

def Ignores (i : ι) (U : Set (ι → ℝ)) : Prop :=
  ∀ x y, (∀ k, k ≠ i → x k = y k) → (x ∈ U ↔ y ∈ U)

theorem Blind.mul (h : Blind i F) (h' : Blind i G) : Blind i (fun x => F x * G x) := by
  intro x y hxy
  dsimp only
  rw [h x y hxy,h' x y hxy]

theorem Ignores.indicator (h : Ignores i U) (h' : Blind i F) : Blind i (U.indicator F) := by
  intro x y hxy
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx,indicator_of_mem ((h x y hxy).mp hx),h' x y hxy]
  rw [indicator_of_notMem hx,indicator_of_notMem (mt (h x y hxy).mpr hx)]

theorem Ignores.one (h : Ignores i U) : Blind i (U.indicator (1 : (ι → ℝ) → ℝ)) :=
  h.indicator fun _ _ _ => rfl

theorem other (h : j ≠ i) : Blind i (term j) :=
  fun _ _ he => congrArg unitScore (he j h)

variable [Fintype ι]

theorem Blind.indep (hf : Measurable F) (h : Blind i F) :
    IndepFun F (fun z => z i) (joint ι) := by
  let S := Finset.univ.erase i
  let T : Finset ι := {i}
  have hi : i ∈ T := by simp [T]
  let fill := fun x : S → ℝ => fun j : ι => if hj : j ∈ S then x ⟨j,hj⟩ else 0
  have hm : Measurable fill := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ S
    · simp only [fill,hj]
      exact measurable_pi_apply _
    simp only [fill,hj]
    exact measurable_const
  have he : (F ∘ fill) ∘ (fun x : ι → ℝ => fun j : S => x j) = F := by
    ext x
    apply h
    intro k hk
    have hk' : k ∈ S := by simp [S,hk]
    simp [fill,hk']
  have ha : iIndepFun (fun k (x : ι → ℝ) => x k) (joint ι) :=
    iIndepFun_pi (X := fun _ : ι => id) (μ := fun _ => normal) fun _ => aemeasurable_id
  have hd := ha.indepFun_finset S T (by simp [S,T]) measurable_pi_apply
  have hn := hd.comp (hf.comp hm) (measurable_pi_apply (X := fun _ : T => ℝ) ⟨i,hi⟩)
  rw [he] at hn
  exact hn

theorem Blind.cancel (hf : Measurable F) (h : Blind i F) :
    (∫ x, F x * term i x ∂joint ι) = 0 := by
  have hu : Measurable unitScore := by unfold unitScore; fun_prop
  have hd : IndepFun F (term i) (joint ι) := (h.indep hf).comp measurable_id hu
  rw [hd.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable
    (term_meas i).aestronglyMeasurable,RefreshNormal.mean,mul_zero]

end OracleCount.Penalised.Extreme.Fast.RefreshBlind
