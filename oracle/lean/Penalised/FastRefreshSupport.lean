module
public import Penalised.FastRefreshGrid
import Mathlib.Tactic

/-! A column of the rotation can affect a cut only through its cumulative sum. Redrawing unobserved columns preserves the optimal count even on ties. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshSupport
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse RefreshBound RefreshBatch PressureGaussian RefreshFrame RefreshPilot RefreshSum RefreshPlan RefreshTies PressureGrid RefreshGrid
open scoped Classical

variable {m : ℕ} {κ : Type} (A : Grid m) (R : Rotation m) (P : Pilot m)

def read (r : ℝ) : RefreshFrame.Space m →ₗ[ℝ] ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => ((i.val:ℝ)+1)*A.step ≤ r),
    (PiLp.proj 2 (fun _ : Fin m => ℝ) i).toLinearMap.comp R.toLinearEquiv.toLinearMap

def column (i : Fin m) (r : ℝ) := read A R r ((EuclideanSpace.basisFun (Fin m) ℝ) i)
def patch (x : Draw m) := {r | ∃ i ∈ P.chosen x, column A R i r ≠ 0}

theorem expand (r : ℝ) (x : Draw m) : read A R r (WithLp.toLp 2 (project (original m) x)) =
    ∑ i, x (i,0) * column A R i r := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  rw [← b.sum_repr (WithLp.toLp 2 (project (original m) x)),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,show (b.repr _).ofLp i = x (i,0) from EuclideanSpace.basisFun_repr ..]
  rfl

theorem path_eq (r t : ℝ) (x : Draw m) :
    path A (inputs R t x) r =
      √6*r^2/2 + √A.step * (t * ∑ i, x (i,0) * column A R i r) := by
  rw [← expand A R r x]
  simp only [path,read,LinearMap.sum_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    PiLp.proj_apply,LinearIsometryEquiv.coe_toLinearEquiv,LinearEquiv.coe_toLinearMap,
    ← Finset.sum_filter,Finset.mul_sum]
  rfl

theorem patch_fixed (x : Draw m) :
    patch A R P (moved (shuffle P) x) = patch A R P x := by
  unfold patch
  rw [show P.chosen (moved (shuffle P) x) = P.chosen x from RefreshPilot.unchanged P x x]

theorem path_fixed (x : Draw m) (r t : ℝ) (hr : r ∉ patch A R P x) :
    path A (inputs R t x) r = path A (inputs R t (moved (shuffle P) x)) r := by
  rw [path_eq,path_eq]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ P.chosen x
  · have hz : column A R i r = 0 := by
      by_contra hn
      exact hr ⟨i,hi,hn⟩
    rw [hz,mul_zero,mul_zero]
  simp [moved,shuffle,replaceOn,hi]

theorem miss_meas (t : ℝ) :
    MeasurableSet {x | ¬ Avoids (patch A R P x) (select A (inputs R t x))} := by
  have hm : Measurable (inputs R t) := (frame (original m) R).meas.const_smul t
  have he : {x | ¬ Avoids (patch A R P x) (select A (inputs R t x))} =
      ⋃ U : Set (Fin m), {x | P.chosen x = U} ∩
        (inputs R t ⁻¹' {z | ¬ Avoids {r | ∃ i ∈ U, column A R i r ≠ 0} (select A z)}) := by
    ext x
    simp only [mem_iUnion,mem_inter_iff,mem_preimage,mem_ofPred_eq,patch]
    simp
  rw [he]
  exact MeasurableSet.iUnion fun U => (RefreshPilot.fibre P U).inter
    (hm (measurable_avoid A _).compl)


variable (Q : Plan m κ) (L : κ → Limits m) (t : ℝ)

/-- At a failed prediction one only needs a bound on the change of count.
When the miss set is empty, this condition is vacuous and the cap can be zero. -/
structure Check (k : κ) : Prop where
  bad : MeasurableSet (L k).bad
  miss : MeasurableSet (L k).miss
  nonneg : 0 ≤ (L k).cap
  shift : ∀ x ∈ active (mask Q k), x ∉ (L k).bad → redraw Q k x ∉ (L k).bad →
    x ∈ (L k).miss ∨ redraw Q k x ∈ (L k).miss →
    |PressureGrid.rate A (inputs R t x) - PressureGrid.rate A (inputs R t (redraw Q k x))| ≤
      (L k).cap
  cuts : ∀ x, x ∉ (L k).bad → x ∉ (L k).miss →
    Avoids (patch A R (Q.pilot k) x) (select A (inputs R t x))

theorem tests {k : κ} (h : Check A R Q L t k) :
    Tests A R Q L t k (patch A R (Q.pilot k)) := by
  refine ⟨h.bad,h.miss,?_,fun x _ => ⟨patch_fixed A R _ x,
    fun r hr => path_fixed A R _ x r t hr⟩,h.cuts⟩
  intro x hx hb hb'
  by_cases he : x ∈ (L k).miss ∨ redraw Q k x ∈ (L k).miss
  · exact h.shift x hx hb hb' he
  obtain ⟨h₁,h₂⟩ := not_or.mp he
  have hy := h.cuts _ hb' h₂
  rw [redraw,patch_fixed] at hy
  have eq := RefreshTies.unchanged A (fun r hr => path_fixed A R _ x r t hr)
    (h.cuts x hb h₁) hy
  unfold redraw
  rw [eq,sub_self,abs_zero]
  exact h.nonneg

end OracleCount.Penalised.Extreme.Fast.RefreshSupport
