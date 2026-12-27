module
public import Penalised.FastCombPrediction
import Mathlib.Tactic

/-! The bridge subspace consists of all zero-sum perturbations within cells supported on the block. Orthogonal projection supplies an explicit admissible bridge family. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombSpace
open Real Set PressureGrid PressureGaussian RefreshFrame CombFrame
open scoped Classical

variable {m q : ℕ} {d l r : ℝ} {G : Grid m}

def fine (m q : ℕ) (d l r : ℝ) : Submodule ℝ (Space m) where
  carrier := {z | CombFine.Local q d l r z.ofLp}
  zero_mem' := by
    constructor
    · intro j
      simp
    intro i hi
    simp at hi
  add_mem' := by
    intro z z' h h'
    change CombFine.Local q d l r z.ofLp at h
    change CombFine.Local q d l r z'.ofLp at h'
    constructor
    · intro j
      simp only [WithLp.ofLp_add,Pi.add_apply,Finset.sum_add_distrib,h.bridge j,h'.bridge j,add_zero]
    intro i hi
    by_cases he : z.ofLp i = 0
    · exact h'.support i (by simpa [he] using hi)
    exact h.support i he
  smul_mem' := by
    intro c z h
    change CombFine.Local q d l r z.ofLp at h
    constructor
    · intro j
      simp only [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,h.bridge j,mul_zero]
    exact fun i hi => h.support i (fun he => hi (by simp [he]))

def proj (m q : ℕ) (d l r : ℝ) : Vec m →ₗ[ℝ] Vec m :=
  let e := WithLp.linearEquiv 2 ℝ (Vec m)
  e.toLinearMap.comp ((fine m q d l r).starProjection.toLinearMap.comp e.symm.toLinearMap)

theorem formula (z : Vec m) :
    proj m q d l r z = ((fine m q d l r).starProjection (WithLp.toLp 2 z)).ofLp := rfl

theorem inside (z : Vec m) : CombFine.Local q d l r (proj m q d l r z) := by
  rw [formula,Submodule.starProjection_apply]
  exact ((fine m q d l r).orthogonalProjectionOnto (WithLp.toLp 2 z)).property

theorem fixed {z : Vec m} (h : CombFine.Local q d l r z) :
    proj m q d l r z = z := by
  have hz : WithLp.toLp 2 z ∈ fine m q d l r := h
  rw [formula,Submodule.starProjection_eq_self_iff.mpr hz]

theorem vanishes (x y b w : ℝ) :
    proj m q d l r (CombUnit.direction q d x y b w) = 0 := by
  let v : Space m := WithLp.toLp 2 (CombUnit.direction q d x y b w)
  have hv : (fine m q d l r).starProjection v = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
    apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    change CombFine.Local q d l r z.ofLp at hz
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct,v] using CombUnit.orthogonal (d:=d) (x:=x) (y:=y) (b:=b) (w:=w) hz.bridge
  change ((fine m q d l r).starProjection v).ofLp = _
  rw [hv]
  rfl

theorem cost (z : Vec m) :
    PressureGaussian.energy (proj m q d l r z) ≤ PressureGaussian.energy z := by
  have he := pow_le_pow_left₀ (norm_nonneg _)
    ((fine m q d l r).norm_starProjection_apply_le (WithLp.toLp 2 z)) 2
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at he
  exact he

theorem affine (A : Vec m →ₗ[ℝ] Vec m) :
    ∃ V : Fin m → Vec m, ∀ i z z', A z i - A z' i = ∑ j, V i j * (z j-z' j) := by
  let e := Pi.basisFun ℝ (Fin m)
  refine ⟨fun i j => A (e j) i,fun i z z' => ?_⟩
  have ha := congrArg (fun u => A u i) (e.sum_repr (z-z'))
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sub,Pi.sub_apply] at ha
  simpa [e,mul_comm] using ha.symm

theorem family (hq : 0 < q) (hc : CombMesh.step q G.step ≤ 1/2)
    (hl : 0 ≤ l) (hr : r ≤ m*G.step) (ho : l ≤ r) (base : Vec m) :
    Family G q (fun z => proj m q G.step l r z + base) l r := by
  apply Family.translate
  refine ⟨hq,hc,hl,hr,ho,affine _,?_,?_⟩
  · intro z z'
    rw [← map_sub]
    exact inside _
  intro z z'
  rw [← map_sub]
  exact cost _

end OracleCount.Penalised.Extreme.Fast.CombSpace
