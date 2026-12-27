module
public import Penalised.FastRefreshMask
import Mathlib.Tactic

/-! A random permutation of coordinates preserves the product Gaussian law when each fixed permutation preserves its own decision event. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshSwap
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask
open scoped Classical

variable {ι : Type}

structure Shuffle (ι : Type) where
  pick : (ι → ℝ) → Equiv.Perm ι
  meas : ∀ e, MeasurableSet {x | pick x = e}
  stable : ∀ (e : Equiv.Perm ι) x, pick (x ∘ e) = e ↔ pick x = e

def moved (S : Shuffle ι) (x : ι → ℝ) := x ∘ S.pick x

def fixed (e : Equiv.Perm ι) : Shuffle ι where
  pick _ := e
  meas f := by by_cases h : e = f <;> simp [h]
  stable _ _ := Iff.rfl

variable [Fintype ι]

theorem permute (e : Equiv.Perm ι) :
    MeasurePreserving (fun x : ι → ℝ => x ∘ e) (joint ι) (joint ι) := by
  have he : (fun x : ι → ℝ => x ∘ e) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm) := by
    funext x i
    have h := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e.symm x (e i)
    rw [e.symm_apply_apply] at h
    exact h.symm
  rw [he]
  exact ⟨(MeasurableEquiv.piCongrLeft ..).measurable,
    Measure.pi_map_piCongrLeft e.symm (fun _ => normal)⟩

theorem preserves (S : Shuffle ι) : MeasurePreserving (moved S) (joint ι) (joint ι) := by
  let A := fun (U : Set (ι → ℝ)) (e : Equiv.Perm ι) => U ∩ {x | S.pick x = e}
  let B := fun U (e : Equiv.Perm ι) => (fun x : ι → ℝ => x ∘ e) ⁻¹' (A U e)
  have h₁ (U) : (⋃ e, A U e) = U := by ext x; simp [A]
  have h₂ (U) : moved S ⁻¹' U = ⋃ e, B U e := by
    ext x
    simp only [mem_preimage,mem_iUnion,B,A,mem_inter_iff,mem_ofPred_eq,S.stable]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨e,h,hx⟩ => by simpa [moved,hx] using h⟩
  have hm {U} (h : MeasurableSet U) (e) : MeasurableSet (A U e) := h.inter (S.meas e)
  have hn {U} (h : MeasurableSet U) (e) : MeasurableSet (B U e) :=
    (permute e).measurable (hm h e)
  have hg : Measurable (moved S) := by
    intro U hu
    rw [h₂]
    exact MeasurableSet.iUnion (hn hu)
  refine ⟨hg,?_⟩
  ext U hu
  have hd : Pairwise (Function.onFun Disjoint (A U)) :=
    fun _ _ h => disjoint_left.mpr fun _ he hf => h (he.2.symm.trans hf.2)
  have hd' : Pairwise (Function.onFun Disjoint (B U)) := by
    intro e f h
    refine disjoint_left.mpr fun x he hf => h ?_
    exact ((S.stable e x).mp he.2).symm.trans ((S.stable f x).mp hf.2)
  rw [Measure.map_apply hg hu,h₂,measure_iUnion hd' (hn hu)]
  conv_rhs => rw [← h₁ U,measure_iUnion hd (hm hu)]
  exact tsum_congr fun e => (permute e).measure_preimage (hm hu e).nullMeasurableSet

/-- On every retained event the refreshed statistic may only read coordinates
whose new values are independent of the old coordinate. -/
def Deletes (S : Shuffle ι) (M : Mask ι) (live : Finset ι) : Prop :=
  ∀ i, ∀ x ∈ M.keep i, ∀ y, (∀ k, k ≠ i → x k = y k) →
    ∀ k ∈ live, moved S x k = moved S y k

omit [Fintype ι] in
theorem Deletes.blind {S : Shuffle ι} {M : Mask ι} {live : Finset ι} (h : Deletes S M live)
    {C : (ι → ℝ) → ℝ} (hc : ∀ x y, (∀ k ∈ live, x k = y k) → C x = C y) (i : ι) :
    Blind i ((M.keep i).indicator (C ∘ moved S)) := by
  intro x y hxy
  by_cases hx : x ∈ M.keep i
  · rw [indicator_of_mem hx,indicator_of_mem ((M.own i x y hxy).mp hx)]
    exact hc _ _ (h i x hx y hxy)
  rw [indicator_of_notMem hx,indicator_of_notMem (mt (M.own i x y hxy).mpr hx)]

end OracleCount.Penalised.Extreme.Fast.RefreshSwap
