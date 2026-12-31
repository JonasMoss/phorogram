module
public import GridCounts.JumpBlock
import Mathlib.Tactic

/-! # Independent vectors of Gaussian increments

For oracle/notes/ratio-one-general.md §1, hypothesis (J). The last
site of one block is the first site of the next. Their increments
use disjoint sets of integer indices.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


private theorem independent_rows {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ}
    {X : ℕ × Fin k → Ω → ℝ} (hX : iIndepFun X μ) (hm : ∀ i, Measurable (X i)) :
    iIndepFun (fun i : ℕ => fun ω j => X (i,j) ω) μ := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S A hA
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let I := {z : ℕ × Fin k | z.1 = i}
    let J := {z : ℕ × Fin k | z.1 ∈ S}
    have hdis : Disjoint I J := by
      refine disjoint_left.mpr fun x hI hJ => hi ?_
      exact (show x.1 = i from hI) ▸ (show x.1 ∈ S from hJ)
    have hind := hX.indepFun_set I J hdis hm
    have hS (l) (hl : l ∈ S) := hA l (Finset.mem_insert_of_mem hl)
    rw [Finset.prod_insert hi,← ih hS,Finset.set_biInter_insert]
    apply (IndepFun_iff _ _ _).mp hind
    · refine ⟨(fun z : I → ℝ => fun j => z ⟨(i,j),rfl⟩) ⁻¹' A i,?_,rfl⟩
      exact (hA _ (Finset.mem_insert_self _ _)).preimage (by fun_prop)
    · refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun hl => ?_
      refine ⟨(fun z : J → ℝ => fun j => z ⟨(l,j),hl⟩) ⁻¹' A l,?_,rfl⟩
      exact (hS l hl).preimage (by fun_prop)

theorem lineSteps_indep {k : ℕ} {u : ℝ} (hk : 0 < k) (hu : 0 < u) :
    iIndepFun (fun i : ℕ => lineSteps k (u*((i:ℝ)*k)) u) lineLaw := by
  let g := fun z : ℕ × Fin k => ((k*z.1+z.2.val:ℕ):ℤ)
  have hg : Function.Injective g := by
    intro x y h
    have he : k*x.1+x.2.val = k*y.1+y.2.val := Int.ofNat_inj.mp h
    refine Prod.ext ?_ (Fin.ext ?_)
    · simpa only [Nat.mul_add_div hk,Nat.div_eq_of_lt x.2.isLt,Nat.div_eq_of_lt y.2.isLt,
        add_zero] using congrArg (· / k) he
    · simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt,Nat.mod_eq_of_lt y.2.isLt]
        using congrArg (· % k) he
  have hind := (latticeNoise_indep 0 hu).precomp hg
  have hm (z) : Measurable (latticeNoise 0 u (g z)) := by
    unfold latticeNoise latticeWalk linePath
    fun_prop
  have rows := independent_rows hind hm
  have h := rows.comp (fun _ z j => √u*z j) (by intro i; fun_prop)
  refine iIndepFun.congr ?_ h
  intro i
  refine Filter.EventuallyEq.of_eq ?_
  funext p j
  simp only [Function.comp_apply,lineSteps,latticeNoise,latticeWalk,g,Pi.sub_apply,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_mul,Nat.cast_one,zero_add,
    Fin.val_succ,← mul_sub,mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hu).ne']
  congr 2 <;> ring

end OracleCount.GridCone
