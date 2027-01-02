module
public import GridCounts.VisitFit
public import GridCounts.VisitGeometryClock
import Mathlib.Tactic

/-! # Second moment on a fixed dyadic root in probability time

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Transfer a
single envelope from the uniform count process. It controls all fits
simultaneously, even on data-dependent subintervals of the root.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_root :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
      {n d k J : ℕ} {T G A B m M E R : ℝ},
      VisitData f n T G A B m M E R → 1 ≤ d → k < 2^d → 1 ≤ (n:ℝ)*width (d+J) →
      ∃ V : (Fin n → ℝ) → ℝ, Measurable V ∧ (∀ z, 0 ≤ V z) ∧
        Integrable (fun z => V z ^ 2) (iidLaw (densLaw f) n) ∧
        (∫ z, V z ^ 2 ∂iidLaw (densLaw f) n) ≤ H ∧
        ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ {a D β₀ : ℝ} {x : ℕ → ℝ} {j : ℕ},
          VisitFit z T G a A B D β₀ x j →
          ((((clockKnots f x j A B).filter fun y => y ∈ Ioc (left d k) (right d k)).image
            (cellOf (d+J))).card:ℝ) ≤ 2*visitFactor m M D E R β₀*V z*√((2:ℝ)^J) := by
  obtain ⟨F,hF,ht⟩ := visit_subblocks
  obtain ⟨D,hD,ho⟩ := visit_oscillation_pair
  refine ⟨20*(1+F+D),by positivity,?_⟩
  intro f _ n d k J T G A B m M E R h hd hk hJ
  obtain ⟨U,hu,hU,hi,ha,hv⟩ := ht n d k J T h.time h.cube.symm hd hk hJ
  obtain ⟨W,hw,_,hj,hb,hp⟩ := ho n d k J T h.time h.cube.symm hd hk hJ
  let V := fun X => 1 + U X * (1 + W X ^ 2)
  have hV : Measurable V := by unfold V; fun_prop
  have hV₂ : Measurable (fun X => V X ^ 2) := hV.pow_const _
  obtain ⟨hVi,hVb⟩ := visit_osc_product hu hw hi hj ha hb
  have ht' := visitTransport_law f n
  refine ⟨V ∘ visitTransport f,hV.comp ht'.measurable,fun z => ?_,
    (ht'.integrable_comp hV₂.aestronglyMeasurable).mpr hVi,?_,?_⟩
  · simp only [Function.comp_apply,V]
    have := hU (visitTransport f z)
    positivity
  · have he := integral_map ht'.measurable.aemeasurable
      (hV₂.aestronglyMeasurable (μ := (iidLaw (densLaw f) n).map (visitTransport f)))
    rw [ht'.map_eq] at he
    exact he.ge.trans hVb
  · filter_upwards [visitTransport_ae h.cont h.pos h.lower (hv.and hp)] with z hz
    obtain ⟨hc,hinj,hpos,hv',hp'⟩ := hz
    intro a D β₀ x j hx
    refine h.fit_block (hU _) hc hinj hpos hv' hp' hx _ ?_ (fun _ hy => (Finset.mem_filter.mp hy).2)
    intro y hy
    obtain ⟨i,hi,hx,he⟩ := clockKnots_mem.mp (Finset.mem_filter.mp hy).1
    exact ⟨i,hi,Ioc_subset_Icc_self hx,he⟩

end OracleCount.GridCone
