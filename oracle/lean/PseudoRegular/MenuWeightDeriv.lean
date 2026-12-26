module

public import PseudoRegular.MenuLinear
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk Finset
local notation "Ω" => ((ℕ → ℝ) × (ℕ → ℝ))
local notation "P" => (gaussLaw.prod gaussLaw)

private theorem update_deriv (a b : Fin m) (ω : Ω) :
    HasDerivAt (fun t => Function.update ω.1 b.val t a.val)
      (if a = b then (1:ℝ) else 0) (ω.1 b) := by
  by_cases h : a = b
  · subst a
    simpa using hasDerivAt_id' (ω.1 b)
  · simp only [Function.update_of_ne (show a.val ≠ b.val from fun he => h (Fin.ext he)), h,
      ite_false]
    exact hasDerivAt_const _ _

theorem gridLin_deriv (A : Fin m → Fin m → ℝ) (a b : Fin m) (ω : Ω) :
    HasDerivAt (fun t => gridLin A (Function.update ω.1 b.val t, ω.2) a)
      (A a b) (ω.1 b) := by
  have hh := HasDerivAt.fun_sum (u := univ) (fun k _ =>
    (update_deriv k b ω).const_mul (A a k))
  simpa [gridLin, mul_ite] using hh

theorem gridGain_deriv {w q : ℕ} (hw : 0 < w) (hm : q*w=m) (ω : Ω) (a : Fin m) :
    HasDerivAt (fun t => countGain (Function.update ω.1 a.val t) w q)
      (-2*gridLin (gridMat m w q) ω a) (ω.1 a) := by
  let A := gridMat m w q
  have hh := HasDerivAt.fun_sum (u := univ) (fun k _ =>
    (update_deriv k a ω).mul (gridLin_deriv A k a ω))
  have he : ∑ k : Fin m, ω.1 k * A k a = gridLin A ω a := by
    refine sum_congr rfl fun k _ => ?_
    unfold A; rw [mul_comm,gridMat_symm]
  simp only [Function.update_eq_self, sum_add_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq', Finset.mem_univ, ite_true, he] at hh
  have hf : (fun t => countGain (Function.update ω.1 a.val t) w q) = (fun t => (q:ℝ) - ∑ k : Fin m, Function.update ω.1 a.val t k.val * gridLin A (Function.update ω.1 a.val t, ω.2) k) := by
    funext t; exact gridMat_gain hw hm _
  rw [hf]
  convert (hasDerivAt_const (ω.1 a) (q:ℝ)).sub hh using 1
  change -2 * gridLin A ω a = 0 - (gridLin A ω a + gridLin A ω a)
  ring

theorem angleWeights_deriv {w q : Fin n → ℕ}
    (hq : ∀ i, 0 < q i ∧ 0 < w i ∧ q i*w i = m)
    (D β θ : ℝ) (ω : Ω) (i : Fin n) (a : Fin m) :
    let p := angleWeights w q D β θ
    let x := fun j => gridLin (gridMat m (w j) (q j)) ω
    HasDerivAt (fun t => p (Function.update ω.1 a.val t,ω.2) i)
      (-2*(β*cos θ)*p ω i*(x i a - gridMean (p ω) x a)) (ω.1 a) := by
  let x := fun j => gridLin (gridMat m (w j) (q j)) ω
  let z := fun t => menuAngle (gridGains w q) (normalGains D) θ
    (Function.update ω.1 a.val t,ω.2)
  have h (j : Fin n) : HasDerivAt (fun t => z t j) (cos θ * (-2 * x j a)) (ω.1 a) :=
    ((gridGain_deriv (hq j).2.1 (hq j).2.2 ω a).const_mul (cos θ)).add_const
      (sin θ * normalGains D ω j)
  have hh := hasDerivAt_menuWeight β (x := z) (v := fun j => cos θ * (-2 * x j a)) h i
  have he : menuWeight β (z (ω.1 a)) = angleWeights w q D β θ ω := by
    simp [z,angleWeights]
  rw [he] at hh
  let p := angleWeights w q D β θ
  have hs : (∑ j, p ω j * (cos θ * (-2 * x j a))) =
      cos θ * (-2 * gridMean (p ω) x a) := by
    rw [gridMean,mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  change (∑ j, angleWeights w q D β θ ω j * (cos θ * (-2 * x j a))) = _ at hs
  rw [hs] at hh
  convert hh using 1
  · rfl
  unfold x p
  ring

end OracleCount.PseudoRegular
