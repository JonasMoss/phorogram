module
public import GridCounts.ConeUnique
import Mathlib.Tactic

/-! # Identification with the integer Gaussian lattice

For oracle/notes/ratio-one-general.md, §§1 and 3, Lemma 1. The normalized
heights form a two-sided walk with iid standard normal increments. The
cost is the integer lattice cost for θ = u³, including the stated tilt.
-/

open Set MeasureTheory ProbabilityTheory Real OracleCount.Penalised.Local
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def latticeWalk (a u : ℝ) (i : ℤ) (p : Path × Path) :=
  (√u)⁻¹ * linePath p (a+u*i)

def latticeNoise (a u : ℝ) (i : ℤ) := latticeWalk a u (i+1) - latticeWalk a u i

variable {u : ℝ}

theorem latticeNoise_indep (a : ℝ) (hu : 0 < u) :
    iIndepFun (latticeNoise a u) lineLaw := by
  refine iIndepFun_iff_finset.mpr fun s => ?_
  obtain ⟨k,hk⟩ := s.finite_toSet.bddBelow
  let j := fun i : s => (i.val-k).toNat
  have hj (i : s) : (j i : ℤ) = i.val-k := Int.toNat_of_nonneg (sub_nonneg.mpr (hk i.property))
  have inj : Function.Injective j := by
    intro i l he
    exact Subtype.ext (by linarith [hj i,hj l,congrArg (fun n : ℕ => (n:ℤ)) he])
  let t := fun n : ℕ => u.toNNReal * n
  have ht : Monotone t := by
    intro i l hil
    unfold t
    gcongr
  have hi := ((linePath_brownian (a+u*k)).toIsPreBrownianReal.hasIndepIncrements.nat ht).precomp inj
  have he (i : s) : (j i : ℝ) = i.val-k := by exact_mod_cast hj i
  have ht' (n : ℕ) : (t n : ℝ) = u*n := by simp [t,Real.coe_toNNReal _ hu.le]
  refine iIndepFun.congr ?_ (hi.comp (fun _ z => (√u)⁻¹*z) (fun _ => measurable_const_mul _))
  intro i
  filter_upwards with p
  simp only [Finset.restrict,Function.comp_apply,ht',Nat.cast_add,Nat.cast_one,he,sub_sub_sub_cancel_right,
    latticeNoise,latticeWalk,Pi.sub_apply,Int.cast_add,Int.cast_one, ← mul_sub]
  rw [show a+u*k+u*((i.val:ℝ)-k+1) = a+u*(i.val+1:ℝ) by ring,
    show a+u*k+u*((i.val:ℝ)-k) = a+u*i.val by ring]

theorem latticeNoise_law (a : ℝ) (hu : 0 < u) (i : ℤ) :
    HasLaw (latticeNoise a u i) (gaussianReal 0 1) lineLaw := by
  have h := gaussianReal_const_mul
    ((linePath_brownian (a+u*i)).hasLaw_eval u.toNNReal) (√u)⁻¹
  have he : NNReal.mk ((√u)⁻¹ ^ 2) (sq_nonneg _) * u.toNNReal = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal u hu.le,
      inv_pow,sq_sqrt hu.le, inv_mul_cancel₀ hu.ne', NNReal.coe_one]
  rw [he,mul_zero] at h
  have ht : a+u*i+(u.toNNReal : ℝ) = a+u*↑(i+1) := by
    rw [Real.coe_toNNReal u hu.le]
    push_cast
    ring
  simpa only [ht,mul_sub,Pi.sub_def,latticeNoise,latticeWalk] using h

theorem latticeWalk_cost (a β : ℝ) (hu : 0 < u) (p : Path × Path) {i j : ℤ} (h : i < j) :
    fee (linePath p) id (β * (u^3)^((2:ℝ)/5)) (a+u*i) (a+u*j) =
      u^3*((j:ℝ)-i)^3/12 + (latticeWalk a u j p - latticeWalk a u i p)^2/((j:ℝ)-i) +
        β * (u^3)^((2:ℝ)/5) := by
  refine fee_lattice (v := 0) (X := fun k => latticeWalk a u k p) hu rfl (fun k => ?_) h
  simp [latticeWalk,mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hu).ne']

end OracleCount.GridCone
